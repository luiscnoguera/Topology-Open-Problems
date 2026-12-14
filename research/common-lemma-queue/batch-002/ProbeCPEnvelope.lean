import Mathlib
open Set

-- CL-002. The closed union condition includes closedness of each member.
def qKSpace (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ s : Set X, (∀ K : Set X, IsCompact K → IsClosed (Subtype.val ⁻¹' s : Set K)) → IsClosed s

def qKNetwork {X : Type*} [TopologicalSpace X] (P : ℕ → Set (Set X)) : Prop :=
  ∀ K U : Set X, IsCompact K → IsOpen U → K ⊆ U →
    ∃ D : Set (Set X), D.Finite ∧ D ⊆ (⋃ n, P n) ∧ K ⊆ ⋃₀ D ∧ ⋃₀ D ⊆ U

theorem cpEnvelope {X : Type*} [TopologicalSpace X] [RegularSpace X] [T1Space X]
    (P : ℕ → Set (Set X)) (hk : qKSpace X) (hn : qKNetwork P)
    (hf : ∀ (n : ℕ) (K : Set X), IsCompact K →
      {S : Set X | S ∈ P n ∧ (S ∩ K).Nonempty}.Finite) :
    ∃ F : ℕ → Set (Set X),
      (∀ n (D : Set (Set X)), D ⊆ F n → IsClosed (⋃₀ D)) ∧ qKNetwork F := by
  show_term bridge_discover
#print axioms cpEnvelope
