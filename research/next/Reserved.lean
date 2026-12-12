open Set
set_option maxHeartbeats 800000
theorem sampleProduct {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [T2Space Z] {A : Set X} {B : Set Y} {p : X × Y → Z}
    (ha : A.Finite) (hb : IsCompact B) (hp : Continuous p) :
    IsClosed (p '' (A ×ˢ B)) := by
  show_term bridge_frontier []
#print axioms sampleProduct
