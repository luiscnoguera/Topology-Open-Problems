import Mathlib
example {P X L : Type} [TopologicalSpace P] [TopologicalSpace X]
    [TopologicalSpace L] (p : L → X) (hp : Continuous p)
    (F : P × X → ℝ) (hF : Continuous F) :
    Continuous (fun z : P × L => F (z.1,p z.2)) := by
  bridge_search
