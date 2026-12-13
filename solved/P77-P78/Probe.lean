open Set
theorem pullDiagonal {X P : Type*} [TopologicalSpace X] [TopologicalSpace P]
    (L : P → X) (hL : Continuous L) (V : Set X) (hv : IsOpen V) :
    IsOpen (L ⁻¹' V) := by
  show_term bridge_discover
theorem readConstant {Y S : Type*} [TopologicalSpace Y] [TopologicalSpace S]
    (p : S) (V : Set (Y × S)) (hv : IsOpen V) :
    IsOpen ((fun y : Y => (y,p)) ⁻¹' V) := by
  show_term bridge_discover
