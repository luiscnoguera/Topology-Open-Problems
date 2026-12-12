import Mathlib
open Set
example {P X : Type} [TopologicalSpace P] [TopologicalSpace X]
    {U : Set P} {V : Set X} (hU : IsOpen U) (hV : IsOpen V) :
    IsOpen (U ×ˢ V) := by
  bridge_search
