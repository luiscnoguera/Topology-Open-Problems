open Set
set_option maxHeartbeats 800000

theorem pullIntersection {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {S T : Set Y} (hf : Continuous f) (hs : IsClosed S) (ht : IsClosed T) :
    IsClosed (f ⁻¹' (S ∩ T)) := by
  show_term bridge_discover
#print axioms pullIntersection

theorem countableTransport {X Y : Type} {A B : Set X} (f : X → Y)
    (ha : A.Countable) (hb : B.Countable) : (f '' (A ∪ B)).Countable := by
  show_term bridge_discover
#print axioms countableTransport

theorem denseEnlargement {X : Type} [TopologicalSpace X] {A B C : Set X}
    (ha : Dense A) (hab : A ⊆ B) (hbc : B ⊆ C) : Dense C := by
  show_term bridge_discover
#print axioms denseEnlargement

theorem connectedProjection {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {S : Set X} {f : X → Y} (hs : IsConnected S) (hf : Continuous f) :
    IsPreconnected (f '' S) := by
  show_term bridge_discover
#print axioms connectedProjection

theorem openRestriction {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {S : Set X} {T : Set Y} {f : X → Y} (hs : IsOpen S) (ht : IsOpen T) (hf : Continuous f) :
    IsOpen (S ∩ f ⁻¹' T) := by
  show_term bridge_discover
#print axioms openRestriction

example {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : X → Y} {T : Set Y} (_hf : Continuous f) (ht : IsOpen T) :
    IsOpen (g ⁻¹' T) := by
  bridge_discover
