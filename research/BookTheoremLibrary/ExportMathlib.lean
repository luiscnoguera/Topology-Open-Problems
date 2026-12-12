import Mathlib

open Lean Elab Command

def selectedBridgeModule (mod : String) : Bool :=
  ["Mathlib.Topology.", "Mathlib.Order.", "Mathlib.SetTheory.",
   "Mathlib.Logic.", "Mathlib.Dynamics.", "Mathlib.MeasureTheory.Topology.",
   "Mathlib.Analysis.Normed.", "Mathlib.Analysis.Convex.",
   "Mathlib.Algebra.Order.", "Mathlib.Data.Set."].any (·.isPrefixOf mod)

elab "#exportBridgeMathlib " output:str : command => liftTermElabM do
  let env ← getEnv
  let output ← IO.FS.Handle.mk output.getString IO.FS.Mode.write
  let entries := env.constants.fold (fun acc name info =>
    match info, env.getModuleIdxFor? name with
    | .thmInfo _, some i =>
      let moduleName := env.header.moduleNames[i.toNat]!.toString
      if !name.isInternal && selectedBridgeModule moduleName then
        acc.push (name, moduleName, info.type)
      else acc
    | _, _ => acc) #[]
  for (name, moduleName, ty) in entries.qsort (fun a b => a.1.toString < b.1.toString) do
    if let some ranges ← findDeclarationRanges? name then
      let fmt ← withOptions (·.setBool `pp.fullNames true) (Meta.ppExpr ty)
      let row := Json.mkObj [
        ("n", toJson name.toString), ("module", toJson moduleName),
        ("l", toJson ranges.range.pos.line), ("type", toJson (fmt.pretty 100))]
      output.putStrLn row.compress

set_option maxHeartbeats 0 in
#exportBridgeMathlib "bridge-mathlib-export.jsonl"
