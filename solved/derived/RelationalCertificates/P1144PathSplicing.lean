import Mathlib

open Set
open scoped BigOperators

namespace P1144PathSplicing

-- The moving cut is allowed to depend continuously on all parameters.
theorem continuous_cut {P X : Type*} [TopologicalSpace P] [TopologicalSpace X]
    (t s : P → ℝ) (f g : P → X)
    (ht : Continuous t) (hs : Continuous s)
    (hf : Continuous f) (hg : Continuous g)
    (hmeet : ∀ p, t p = s p → f p = g p) :
    Continuous (fun p => if t p ≤ s p then f p else g p) :=
  hf.if_le hg ht hs hmeet

-- Approximate contractions supply a preconnected superset inside
-- every neighborhood, even when S itself is not known connected.
theorem preconnected_of_neighborhood_bridges {X : Type*} [TopologicalSpace X]
    [NormalSpace X] (S : Set X) (hs : IsClosed S)
    (h : ∀ O : Set X, IsOpen O → S ⊆ O →
      ∃ C : Set X, IsPreconnected C ∧ S ⊆ C ∧ C ⊆ O) :
    IsPreconnected S := by
  apply (isPreconnected_iff_subset_of_fully_disjoint_closed hs).2
  intro u v hu hv hsuv huv
  obtain ⟨U, V, hU, hV, huU, hvV, hUV⟩ := normal_separation hu hv huv
  have hS : S ⊆ U ∪ V := by
    intro x hx
    rcases hsuv hx with hxu | hxv
    · exact Or.inl (huU hxu)
    · exact Or.inr (hvV hxv)
  obtain ⟨C, hC, hSC, hCUV⟩ := h (U ∪ V) (hU.union hV) hS
  rcases hC.subset_or_subset hU hV hUV hCUV with hleft | hright
  · left
    intro x hx
    rcases hsuv hx with hxu | hxv
    · exact hxu
    · exact (Set.disjoint_left.mp hUV (hleft (hSC hx)) (hvV hxv)).elim
  · right
    intro x hx
    rcases hsuv hx with hxu | hxv
    · exact (Set.disjoint_left.mp hUV (huU hxu) (hright (hSC hx))).elim
    · exact hxv

-- A homeomorphic endpoint transition, preserving the two sides of
-- the intermediate cut in relative coordinates, makes the patch
-- bijective. This checks the exact algebraic compatibility condition.
theorem patch_bijective {X : Type*} (S : Set X) [DecidablePred (· ∈ S)]
    (P Q : X ≃ X)
    (hside : ∀ x, x ∈ S ↔ P.symm (Q x) ∈ S) :
    Function.Bijective (fun x => if x ∈ S then Q x else P x) := by
  constructor
  · intro x y hxy
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
    · simp only [if_pos hx, if_pos hy] at hxy
      exact Q.injective hxy
    · simp only [if_pos hx, if_neg hy] at hxy
      have he : P.symm (Q x) = y := by rw [hxy, Equiv.symm_apply_apply]
      exact (hy (he ▸ (hside x).mp hx)).elim
    · simp only [if_neg hx, if_pos hy] at hxy
      have he : P.symm (Q y) = x := by rw [← hxy, Equiv.symm_apply_apply]
      exact (hx (he ▸ (hside y).mp hy)).elim
    · simp only [if_neg hx, if_neg hy] at hxy
      exact P.injective hxy
  · intro y
    by_cases hy : P.symm y ∈ S
    · have hx : Q.symm y ∈ S := (hside (Q.symm y)).mpr (by simpa using hy)
      refine ⟨Q.symm y, ?_⟩
      rw [if_pos hx, Equiv.apply_symm_apply]
    · refine ⟨P.symm y, ?_⟩
      rw [if_neg hy, Equiv.apply_symm_apply]

-- Even arbitrary continuous schedules cannot avoid this necessary
-- variation budget once their ordered hitting times are sampled.
theorem step_drop_le (x y a b : ℝ) (hx : x ≤ y)
    (hp : x+a ≤ y+b) :
    max 0 (a-b) ≤ y-x := by
  apply max_le <;> linarith

theorem variation_budget (x a : ℕ → ℝ) (N : ℕ)
    (hx : ∀ k < N, x k ≤ x (k+1))
    (hp : ∀ k < N, x k+a k ≤ x (k+1)+a (k+1)) :
    (∑ k ∈ Finset.range N, max 0 (a k-a (k+1))) ≤ x N-x 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have hprev := ih (fun k hk => hx k (by omega)) (fun k hk => hp k (by omega))
    have hlast := step_drop_le (x N) (x (N+1)) (a N) (a (N+1))
      (hx N (by omega)) (hp N (by omega))
    linarith

theorem excess_drop_obstructs (x a : ℕ → ℝ) (N : ℕ)
    (hx : ∀ k < N, x k ≤ x (k+1))
    (h : x N-x 0 < ∑ k ∈ Finset.range N, max 0 (a k-a (k+1))) :
    ¬ (∀ k < N, x k+a k ≤ x (k+1)+a (k+1)) := by
  intro hp
  exact (not_lt_of_ge (variation_budget x a N hx hp)) h

#print axioms continuous_cut
#print axioms preconnected_of_neighborhood_bridges
#print axioms patch_bijective
#print axioms step_drop_le
#print axioms variation_budget
#print axioms excess_drop_obstructs

end P1144PathSplicing
