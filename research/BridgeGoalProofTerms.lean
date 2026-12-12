import Mathlib

-- Explicit terms emitted by the bounded search. No search tactic is used here.
open Set Filter Topology

namespace BridgeGoalProofTerms

theorem compact_image {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {s : Set X} (h₁ : IsCompact s) (h₂ : Continuous f) :
    IsCompact (f '' s) := by
  exact IsCompact.image h₁ h₂

theorem compact_closed {X : Type} [TopologicalSpace X] [T2Space X]
    {s : Set X} (h : IsCompact s) : IsClosed s := by
  exact IsCompact.isClosed h

theorem connected_image {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {s : Set X} (h₁ : IsConnected s) (h₂ : Continuous f) :
    IsConnected (f '' s) := by
  exact IsConnected.image h₁ f (Continuous.continuousOn h₂)

theorem closed_quotient {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (h₁ : Continuous f) (h₂ : IsClosedMap f) (h₃ : Function.Surjective f) :
    IsQuotientMap f := by
  exact IsClosedMap.isQuotientMap h₂ h₁ h₃

theorem closure_mono_test {X : Type} [TopologicalSpace X] {s t : Set X} (h : s ⊆ t) :
    closure s ⊆ closure t := by
  exact closure_mono h

theorem countable_union {X : Type} {s : ℕ → Set X} (h : ∀ n, (s n).Countable) :
    (⋃ n, s n).Countable := by
  exact countable_iUnion h

theorem dense_superset {X : Type} [TopologicalSpace X] {s t : Set X} (h : Dense s) (hs : s ⊆ t) :
    Dense t := by
  exact Dense.mono hs h

theorem compact_prod {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {s : Set X} {t : Set Y} (hs : IsCompact s) (ht : IsCompact t) :
    IsCompact (s ×ˢ t) := by
  exact IsCompact.prod hs ht

#print axioms compact_image
#print axioms compact_closed
#print axioms connected_image
#print axioms closed_quotient
#print axioms closure_mono_test
#print axioms countable_union
#print axioms dense_superset
#print axioms compact_prod

end BridgeGoalProofTerms
