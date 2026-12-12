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

private def axiomsOK (g : MVarId) (term : Expr) : TacticM Bool := g.withContext do
  -- Rebind the used local context so a let-bound value cannot conceal an axiom.
  let closed ← instantiateMVars (← mkLambdaFVars (← getLCtx).getFVars term (usedOnly := true))
  if closed.hasMVar || closed.hasFVar then return false
  for n in closed.getUsedConstants do
    for ax in ← Lean.collectAxioms n do
      if !([``propext, ``Classical.choice, ``Quot.sound].contains ax) then return false
  return true

/-- The environment is fixed for one search, even while proof states backtrack. -/
private structure Candidate where
  name : Name
  type : Expr

private abbrev Index := Std.HashMap Name (Array Candidate)

private def makeIndex : TacticM Index := do
  let env ← getEnv
  return env.constants.fold (fun (acc : Index) n ci =>
    match ci with
    | .thmInfo _ =>
      match env.getModuleIdxFor? n with
      | some i =>
        let gh := head ci.type
        if gh == .anonymous || n.isInternal || !selected env.header.moduleNames[i.toNat]! then acc
        else
          let entry := ⟨n,ci.type⟩
          acc.insert gh ((acc.getD gh #[]).push entry)
      | none => acc
    | _ => acc) {}

private def rankIndexed (idx : Index) (target : Expr) (limit : Nat) : TacticM (Array Name) := do
  let ts := symbols (conclusion target)
  let localHeads := (← getLCtx).foldl (fun acc d => head d.type :: acc) []
  let hits := (idx.getD (head target) #[]).map (fun r =>
    (r.name,grade ts (symbols (conclusion r.type)) localHeads (inputs r.type) r.name))
  let sorted := hits.qsort fun a b =>
    if a.2 == b.2 then a.1.toString < b.1.toString else a.2 > b.2
  return (sorted.extract 0 limit).map (·.1)

/-- Keep enough of Lean's enclosing heartbeat budget to report an ordinary
bounded-search failure (and to elaborate the caller's remaining proof). -/
private def headroom : TacticM Bool := do
  let ctx ← readThe Core.Context
  if ctx.maxHeartbeats == 0 then return true
  return (← IO.getNumHeartbeats) - ctx.initHeartbeats + 24000000 < ctx.maxHeartbeats

private structure Task where
  goal : MVarId
  depth : Nat
  ancestors : List Expr := []

/-- Keep unresolved siblings on the agenda. Choosing a witness for one
premise is tentative until *all* sibling premises are closed. -/
private partial def prove (idx : Index) (fuel : IO.Ref Nat) (root : MVarId)
    (agenda : List Task) (steps : List Name) (ruleBudget : Nat) :
    TacticM (Option (List Name)) := do
  let task :: rest := agenda | do
    let term ← instantiateMVars (mkMVar root)
    if !term.hasMVar && (← axiomsOK root term) then return some steps.reverse
    return none
  let g := task.goal
  if ← g.isAssigned then return ← prove idx fuel root rest steps ruleBudget
  g.withContext do
    let ty ← instantiateMVars (← g.getType)
    let attempt (action : TacticM (Option (List Name))) : TacticM (Option (List Name)) := do
      if (← fuel.get) == 0 || !(← headroom) then return none
      fuel.modify (· - 1)
      let saved ← Tactic.saveState
      try
        if let some answer ← action then return some answer
      catch _ => pure ()
      saved.restore
      return none
    -- Restrict by head only when both are stable; dependent terms still
    -- undergo normal Lean definitional equality checking.
    let locals ← getLCtx
    for d in locals do
      if d.isImplementationDetail then continue
      let t ← instantiateMVars d.type
      let h := head t
      if !t.hasExprMVar && !ty.hasExprMVar && !h.isAnonymous &&
          !(head ty).isAnonymous && h != head ty then continue
      if let some answer ← attempt (do
        if !(← isDefEq ty d.type) then return none
        unless ← g.isAssigned do g.assign d.toExpr
        prove idx fuel root rest steps ruleBudget) then return some answer
    if (← isClass? ty).isSome then
      if let some answer ← attempt (do
        let some e ← synthInstance? ty | return none
        unless ← g.isAssigned do g.assign e
        prove idx fuel root rest steps ruleBudget) then return some answer
    if task.depth == 0 || ruleBudget == 0 || task.ancestors.contains ty || (← fuel.get) == 0 || !(← headroom) then
      return none
    if ty.isForall then
      if let some answer ← attempt (do
        let (_, next) ← g.intro1
        prove idx fuel root (⟨next,task.depth,task.ancestors⟩ :: rest) steps ruleBudget) then
        return some answer
    let mut hits ← rankIndexed idx ty (if task.ancestors.isEmpty then 22 else 13)
    if head ty == ``And then hits := #[``And.intro] ++ hits
    for n in hits do
      if (← fuel.get) == 0 || !(← headroom) then break
      if let some answer ← attempt (do
        let premises ← g.applyConst n
        if premises.length > 5 then return none
        let pending := premises.map (fun g' => ⟨g',task.depth-1,ty :: task.ancestors⟩)
        prove idx fuel root (pending ++ rest) (n :: steps) (ruleBudget-1)) then return some answer
    return none

private def searchChain (g : MVarId) : TacticM (Option (List Name)) := do
  if !(← headroom) then return none
  let idx ← makeIndex
  for (depth, count, attempts) in [(2,3,350),(3,5,1100),(4,7,2300)] do
    if !(← headroom) then break
    let steps ← IO.mkRef attempts
    if let some chain ← prove idx steps g [⟨g,depth,[]⟩] [] count then
      replaceMainGoal []
      return some chain
  return none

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
      if !term.hasMVar && term.getUsedConstants.contains name && (← axiomsOK g term) then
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
  if let some chain ← searchChain g then
    logInfo m!"bridge_search: verified {chain.length}-rule proof: {String.intercalate " → " (chain.map Name.toString)}"
    return
  unless ← headroom do
    throwError "bridge_search: no proof in the allotted heartbeat budget"
  match ← firstObligation rules with
  | some (n,t) => throwError "bridge_search: no proof in budget. Candidate {n} leaves an obligation: {t}"
  | none => throwError "bridge_search: no proof in budget among {rules.size} conclusion-matched candidates"

end BridgeGoal
