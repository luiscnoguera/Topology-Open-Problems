-- Appended only for the opt-in trusted source mode, in the kernel file.
namespace BridgeGoal
open Lean Meta Elab Tactic

private structure Route where
  snapshot : Tactic.SavedState
  pending : List MVarId
  used : List (Name × MVarId)
  localCount : Nat
  score : Nat

private structure Search where
  root : MVarId
  names : Array Name
  fuel : IO.Ref Nat
  best : IO.Ref (Option Route)
  explicitPool : Bool
  shallow : Bool
  failures : IO.Ref (Array String)

private partial def explore (s : Search) (todo : List Task) (gaps : List MVarId)
    (steps : List (Name × MVarId)) (hits : Nat) : TacticM Unit := do
  if (← s.fuel.get) == 0 || !(← headroom) then return
  s.fuel.modify (· - 1)
  if let some best ← s.best.get then
    if best.pending.isEmpty || best.pending.length < gaps.length then return
  let task :: tail := todo | do
    if steps.isEmpty && !gaps.isEmpty then return
    let term ← instantiateMVars (mkMVar s.root)
    if gaps.isEmpty && (term.hasMVar || !(← axiomsOK s.root term)) then return
    for g in gaps do
      let ty ← instantiateMVars (← g.getType)
      if ty.hasMVar || !(← isProp ty) then return
    let score := gaps.length * 1000 + steps.length + (50 - hits * 3)
    if let some old ← s.best.get then
      if old.score <= score then return
    s.best.set (some ⟨← Tactic.saveState, gaps.reverse, steps.reverse, hits, score⟩)
    return
  let g := task.goal
  if ← g.isAssigned then return ← explore s tail gaps steps hits
  g.withContext do
    let ty ← instantiateMVars (← g.getType)
    let saved ← Tactic.saveState
    for d in ← getLCtx do
      if d.isImplementationDetail || d.isAuxDecl then continue
      if ← isDefEq ty d.type then
        unless ← g.isAssigned do g.assign d.toExpr
        explore s tail gaps steps (hits+1)
        saved.restore
        if !ty.hasMVar then return
      saved.restore
    if (← isClass? ty).isSome && !(← isProp ty) then
      if let some term ← synthInstance? ty then
        g.assign term
        explore s tail gaps steps hits
      saved.restore
      return
    if !(s.shallow && ty.hasExprMVar) && task.depth > 0 && !task.ancestors.contains ty then
      for n in s.names do
        if (← s.fuel.get) == 0 || !(← headroom) then return
        if let some b ← s.best.get then
          if b.pending.isEmpty then return
        let h := head (← getConstInfo n).type
        if (!s.explicitPool || ty.hasExprMVar) && !h.isAnonymous && !(head ty).isAnonymous && h != head ty then continue
        s.fuel.modify (· - 1)
        let sub ← try
          pure (some (← g.applyConst n))
        catch e =>
          if (← s.failures.get).size < 6 then
            let msg ← e.toMessageData.toString
            s.failures.modify (·.push (toString n ++ ": " ++ msg.take 300))
          pure none
        if let some children := sub then
          -- Bind shared parameters from a matching sibling before asking Lean
          -- to compare ground propositions with different syntactic heads.
          let children ← if s.explicitPool then do
            let heads := (← getLCtx).foldl (fun acc d => head d.type :: acc) []
            let (matched, other) ← children.partitionM fun c => do
              return heads.contains (head (← c.getType))
            pure (matched ++ other)
          else pure children
          let more := children.map fun c => Task.mk c (task.depth-1) (ty :: task.ancestors)
          explore s (more ++ tail) gaps ((n,g)::steps) hits
        saved.restore
    if !steps.isEmpty && (← isProp ty) then
      explore s tail (g::gaps) steps hits

elab "bridge_frontier" "[" ids:ident,* "]" : tactic => do
  let root ← getMainGoal
  let names ← ids.getElems.mapM fun i => resolveGlobalConstNoOverload i
  let names := if names.isEmpty then
    #[``IsCompact.isClosed, ``IsCompact.union, ``IsCompact.image,
      ``IsCompact.image_of_continuousOn, ``IsCompact.of_isClosed_subset,
      ``ContinuousOn.mono, ``Continuous.continuousOn, ``Set.Finite.isCompact,
      ``IsClosed.prod, ``IsClosed.inter, ``IsClosed.union, ``IsCompact.prod,
      ``Continuous.comp, ``IsConnected.image, ``Set.Finite.image]
    else names
  let s : Search := ⟨root,names,← IO.mkRef 180,← IO.mkRef none,!ids.getElems.isEmpty,true,← IO.mkRef #[]⟩
  let initial ← Tactic.saveState
  explore s [⟨root,6,[]⟩] [] [] 0
  initial.restore
  s.fuel.modify (· + 332)
  if !(← s.best.get).any (·.pending.isEmpty) then
    explore {s with shallow := false} [⟨root,6,[]⟩] [] [] 0
    initial.restore
  let exhausted := (← s.fuel.get) == 0 || !(← headroom)
  let some best ← s.best.get | throwError "frontier abstained; budget={exhausted}; diagnostics={← s.failures.get}"
  best.snapshot.restore
  let mut trace := #[]
  for (n,g) in best.used do
    let app ← instantiateMVars (mkMVar g)
    let args ← app.getAppArgs.mapM fun a => do return (← ppExpr a).pretty
    let decl ← getConstInfo n
    let env ← getEnv
    let origin := (env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!
    trace := trace.push (Json.mkObj [("rule",toJson n.toString),("module",toJson (toString origin)),
      ("signature",toJson (← ppExpr decl.type).pretty),("arguments",toJson args),
      ("conclusion",toJson (← ppExpr (← instantiateMVars (← g.getType))).pretty)])
  let gaps ← best.pending.mapM fun g => do return (← ppExpr (← instantiateMVars (← g.getType))).pretty
  let mut context := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail || d.isAuxDecl then continue
    context := context.push (Json.mkObj [("name",toJson d.userName.toString),
      ("type",toJson (← ppExpr d.type).pretty)])
  let report := Json.mkObj [("schema",toJson "lean-frontier.v1"),
    ("goal",toJson (← ppExpr (← root.getType)).pretty),("context",Json.arr context),
    ("classification",toJson (if gaps.isEmpty then "term-awaiting-replay" else "research-hypothesis")),
    ("steps",Json.arr trace),("pending",toJson gaps),
    ("first",toJson gaps.head?),("localUses",toJson best.localCount),
    ("budgetReached",toJson exhausted),("attempts",toJson (512 - (← s.fuel.get))),
    ("applicationDiagnostics",toJson (← s.failures.get))]
  if !best.pending.isEmpty then
    initial.restore
    throwError "BRIDGE_JSON {report.compress}"
  logInfo m!"BRIDGE_JSON {report.compress}"
  replaceMainGoal []
end BridgeGoal

-- For closing goals, retain the broad legacy search as a fallback.
-- Use bridge_frontier directly to inspect partial routes.
macro "bridge_both" : tactic => `(tactic| first | bridge_frontier [] | bridge_search)
