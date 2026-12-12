import Mathlib

open Set Filter Topology
namespace NetworkScopeControls

universe u v
variable {X : Type u} [TopologicalSpace X] {J : Type v}

/-- Local countability with exactly the same neighborhood test as
Mathlib's local finiteness, replacing finite by countable. -/
def LocallyCountableFamily (A : J → Set X) : Prop :=
  ∀ x : X, ∃ W ∈ 𝓝 x, {i | (A i ∩ W).Nonempty}.Countable

theorem locally_countable_of_locally_finite {A : J → Set X} (hA : LocallyFinite A) :
    LocallyCountableFamily A := by
  intro x
  obtain ⟨W, hW, hfin⟩ := hA x
  exact ⟨W,hW,hfin.countable⟩

def arm (n : ℕ) : Set ℕ := {0,n+1}

theorem arm_injective : Function.Injective arm := by
  intro i j h
  have hi : i+1 ∈ arm i := by simp [arm]
  rw [h] at hi
  simpa [arm] using hi

/-- Distinct sets, not repeated indices: the given countable layer is
not locally finite. This does not exclude repartition into other layers. -/
theorem countable_layer_need_not_be_locally_finite :
    LocallyCountableFamily arm ∧ ¬ LocallyFinite arm := by
  constructor
  · intro x
    exact ⟨univ, univ_mem, Set.to_countable _⟩
  · intro h
    have hzero : {n | 0 ∈ arm n}.Finite := h.point_finite 0
    have huniv : {n | 0 ∈ arm n} = univ := eq_univ_of_forall (fun n => by simp [arm])
    rw [huniv] at hzero
    exact Set.infinite_univ hzero

#print axioms locally_countable_of_locally_finite
#print axioms arm_injective
#print axioms countable_layer_need_not_be_locally_finite
end NetworkScopeControls
