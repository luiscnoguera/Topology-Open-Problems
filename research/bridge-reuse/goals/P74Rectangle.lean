open Set Topology
theorem p74_evaluation_rectangle {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (U : Set X) (hU : IsOpen U) : IsOpen (U ×ˢ (univ : Set Y)) := by
  show_term bridge_discover
#print axioms p74_evaluation_rectangle
