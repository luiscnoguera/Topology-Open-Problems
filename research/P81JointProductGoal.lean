import Mathlib
example {P X L : Type} [TopologicalSpace P] [TopologicalSpace X]
    [TopologicalSpace L] (p : L → X) (hp : Continuous p) :
    Continuous (fun z : P × L => (z.1,p z.2)) := by
  bridge_search
