import Mathlib
example {P X L : Type} [TopologicalSpace P] [TopologicalSpace X]
    [TopologicalSpace L] (p : L → X) (hp : Continuous p) :
    Continuous (p ∘ (Prod.snd : P × L → L)) := by
  bridge_search
