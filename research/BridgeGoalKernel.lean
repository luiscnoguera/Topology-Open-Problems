import Mathlib
import Lean.Util.CollectAxioms

open Lean Meta Elab Tactic

namespace BridgeGoal

/-- Names of constants in a type, independent of its binder names. -/
private def symbols (e : Expr) : List Name :=
  e.getUsedConstants.toList.filter fun n =>
    !n.isInternal && !([``Nat, ``OfNat.ofNat, ``Bool, ``instOfNatNat].contains n)

private partial def conclusion : Expr → Expr
  | .forallE _ _ b _ => conclusion b
  | .mdata _ b => conclusion b
  | e => e

private def head (e : Expr) : Name :=
  match (conclusion e).getAppFn with
  | .const n _ => n
  | _ => .anonymous

private partial def inputs : Expr → List Name
  | .forallE _ t b _ =>
    let n := head t
    if n == .anonymous then inputs b else n :: inputs b
  | .mdata _ b => inputs b
  | _ => []

private def selected (n : Name) : Bool :=
  ["Mathlib.Topology.", "Mathlib.Data.Set.", "Mathlib.Order.", "Mathlib.Logic.",
    "Mathlib.SetTheory.", "Mathlib.Analysis.Normed."].any (·.isPrefixOf n.toString)

private def grade (target body : List Name) (localHeads premises : List Name) (n : Name) : Int :=
  let common := body.countP target.contains
  let missing := premises.toArray.foldl (fun acc x => if localHeads.contains x then acc else acc + 1) 0
  let extra := body.length - common
  10 * (Int.ofNat common) - 7 * (Int.ofNat extra) - 2 * (Int.ofNat missing)
    - (Int.ofNat (n.toString.length / 18))

private def rank (g : MVarId) (limit : Nat) : TacticM (Array Name) := g.withContext do
  let target ← instantiateMVars (← g.getType)
  let gh := head target
  if gh == .anonymous then return #[]
  let syms := symbols (conclusion target)
  let localHeads := (← getLCtx).foldl (fun acc d => head d.type :: acc) []
  let env ← getEnv
  let hits := env.constants.fold (fun acc n type =>
    match type with
    | .thmInfo _ =>
      if head type.type != gh || n.isInternal then acc else
      match env.getModuleIdxFor? n with
      | some i =>
        let ty := type.type
        if selected env.header.moduleNames[i.toNat]! then
          acc.push (n,grade syms (symbols (conclusion ty)) localHeads (inputs ty) n)
        else acc
      | none => acc
    | _ => acc) #[]
  let sorted := hits.qsort fun a b =>
    if a.2 == b.2 then a.1.toString < b.1.toString else a.2 > b.2
  return (sorted.extract 0 limit).map (·.1)

private def axiomsOK (term : Expr) : TacticM Bool := do
  for n in term.getUsedConstants do
    for ax in ← Lean.collectAxioms n do
      if !([``propext, ``Classical.choice, ``Quot.sound].contains ax) then return false
  return true

private def tryRule (g : MVarId) (name : Name) (adapt : Bool) : TacticM Bool := do
  let saved ← Tactic.saveState
  let lemmaId := mkIdent name
  try
    if adapt then
      evalTactic (← `(tactic|
        apply $lemmaId:ident <;>
          first
          | assumption
          | (apply Continuous.continuousOn <;> assumption)
          | (apply Continuous.continuousAt <;> assumption)
          | (apply Function.Bijective.injective <;> assumption)
          | (apply Function.Bijective.surjective <;> assumption)
          | (apply IsConnected.isPreconnected <;> assumption)))
    else
      evalTactic (← `(tactic| first | exact $lemmaId:ident | (apply $lemmaId:ident <;> assumption)))
    let goals ← getGoals
    if goals.isEmpty then
      let term ← instantiateMVars (mkMVar g)
      if !term.hasMVar && term.getUsedConstants.contains name && (← axiomsOK term) then
        return true
  catch _ => pure ()
  saved.restore
  return false

private def firstObligation (names : Array Name) : TacticM (Option (Name × String)) := do
  for n in names do
    let saved ← Tactic.saveState
    let lemmaId := mkIdent n
    let result ← try
      evalTactic (← `(tactic| apply $lemmaId:ident <;> (try assumption)))
      match ← getGoals with
      | next :: _ =>
        next.withContext do
          let fmt ← ppExpr (← instantiateMVars (← next.getType))
          pure <| some (n,fmt.pretty 100)
      | _ => pure none
    catch _ => pure none
    saved.restore
    if result.isSome then return result
  return none

elab "bridge_search" : tactic => do
  let g ← getMainGoal
  if (← getGoals).length != 1 then
    throwError "bridge_search expects one goal; focus the desired subgoal first"
  let rules ← rank g 18
  let mut k : Nat := 0
  for n in rules do
    k := k+1
    if ← tryRule g n false then
      logInfo m!"bridge_search: verified direct candidate {n} (rank {k})"
      return
  k := 0
  for n in rules do
    k := k+1
    if ← tryRule g n true then
      logInfo m!"bridge_search: verified bounded composition with {n} (rank {k})"
      return
  match ← firstObligation rules with
  | some (n,t) => throwError "bridge_search: no proof in budget. Candidate {n} leaves an obligation: {t}"
  | none => throwError "bridge_search: no proof in budget among {rules.size} conclusion-matched candidates"

end BridgeGoal
