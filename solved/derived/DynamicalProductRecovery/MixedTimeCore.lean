import Mathlib

namespace MixedTimeRecovery

def invariantCore {T X : Type*} (φ : T → X → X) (N : Set X) : Set X :=
  {x | ∀ t, φ t x ∈ N}

theorem core_product {T X Y : Type*} (φ : T → X → X) (ψ : T → Y → Y)
    (N : Set X) (M : Set Y) :
    invariantCore (fun t (z : X × Y) => (φ t z.1, ψ t z.2)) (N ×ˢ M) =
      invariantCore φ N ×ˢ invariantCore ψ M := by
  ext z
  change (∀ t, φ t z.1 ∈ N ∧ ψ t z.2 ∈ M) ↔
    (∀ t, φ t z.1 ∈ N) ∧ (∀ t, ψ t z.2 ∈ M)
  exact ⟨fun h => ⟨fun t => (h t).1, fun t => (h t).2⟩,
    fun h t => ⟨h.1 t, h.2 t⟩⟩

theorem core_reverse {X : Type*} (φ : ℝ → X → X) (N : Set X) :
    invariantCore (fun t => φ (-t)) N = invariantCore φ N := by
  ext x
  change (∀ t : ℝ, φ (-t) x ∈ N) ↔ (∀ t : ℝ, φ t x ∈ N)
  constructor
  · intro h t
    simpa only [neg_neg] using h (-t)
  · intro h t
    exact h (-t)

def eventuallyInside {X : Type*} (φ : ℝ → X → X) (N U : Set X) : Prop :=
  ∃ T : ℝ, ∀ t ≥ T, ∀ x ∈ N, φ t x ∈ U

theorem entrance_product {X Y : Type*} (φ : ℝ → X → X) (ψ : ℝ → Y → Y)
    (N U : Set X) (M V : Set Y) (h : eventuallyInside φ N U)
    (k : eventuallyInside ψ M V) :
    eventuallyInside (fun t (z : X × Y) => (φ t z.1, ψ t z.2)) (N ×ˢ M) (U ×ˢ V) := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := k
  refine ⟨max a b, ?_⟩
  intro t ht z hz
  exact ⟨ha t (le_trans (le_max_left a b) ht) z.1 hz.1,
    hb t (le_trans (le_max_right a b) ht) z.2 hz.2⟩

#print axioms core_product
#print axioms core_reverse
#print axioms entrance_product
end MixedTimeRecovery
