import Mathlib
example {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [DiscreteTopology X]
    (p : X → Y) : Continuous p := by
  bridge_search
