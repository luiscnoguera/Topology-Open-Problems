import Mathlib

open Set
namespace ClosedLayerGluing

variable {X : Type*} [TopologicalSpace X]

/-- The finite diagonal of a countable matrix of closed shrinking layers. -/
def diag (C : ℕ → ℕ → Set X) (n : ℕ) : Set X :=
  ⋃ i ∈ Finset.range (n+1), C i n

/-- Local increasing closed shrinkings on countably many pieces glue
to one global increasing closed shrinking. -/
theorem diagonal_closed (C : ℕ → ℕ → Set X) (U : ℕ → Set X)
    (hC : ∀ i n, IsClosed (C i n))
    (hmono : ∀ i, Monotone (C i))
    (hsub : ∀ i n, C i n ⊆ U n)
    (hcover : ∀ x : X, ∃ i n, x ∈ C i n) :
    ∃ D : ℕ → Set X, (∀ n, IsClosed (D n)) ∧ Monotone D ∧
      (∀ n, D n ⊆ U n) ∧ (∀ x : X, ∃ n, x ∈ D n) := by
  refine ⟨diag C, ?_, ?_, ?_, ?_⟩
  · intro n
    exact isClosed_biUnion_finset (fun i _ => hC i n)
  · intro n m hnm x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
    have hi' : i ∈ Finset.range (m+1) :=
      Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega)
    exact mem_iUnion₂.mpr ⟨i, hi', hmono i hnm hxi⟩
  · intro n x hx
    obtain ⟨i, _, hi⟩ := mem_iUnion₂.mp hx
    exact hsub i n hi
  · intro x
    obtain ⟨i, n, hx⟩ := hcover x
    let m := max i n
    have hi : i ∈ Finset.range (m+1) := Finset.mem_range.mpr
      (Nat.lt_succ_of_le (le_max_left i n))
    exact ⟨m, mem_iUnion₂.mpr ⟨i, hi, hmono i (le_max_right i n) hx⟩⟩

omit [TopologicalSpace X] in
/-- A finite-index bound on the open shrinking cut at earlier layers. -/
theorem closed_cut_point_finite (D U : ℕ → Set X)
    (hm : Monotone D) (x : X) (h : ∃ n, x ∈ D n) :
    {n : ℕ | x ∈ U (n+1) \ D n}.Finite := by
  obtain ⟨N, hN⟩ := h
  apply (Finset.range N).finite_toSet.subset
  intro n hn
  apply Finset.mem_range.mpr
  by_contra hlt
  exact hn.2 (hm (Nat.le_of_not_gt hlt) hN)

end ClosedLayerGluing

namespace NeighborhoodProduct

variable {A B : Type*}

/-- An indexed point-finite neighborhood assignment in each factor
gives an indexed point-finite assignment in the product. -/
theorem finite_product_observers (U : A → Set A) (V : B → Set B)
    (hU : ∀ a, {u | a ∈ U u}.Finite)
    (hV : ∀ b, {v | b ∈ V v}.Finite) (a : A) (b : B) :
    {p : A × B | a ∈ U p.1 ∧ b ∈ V p.2}.Finite := by
  apply ((hU a).prod (hV b)).subset
  intro p hp
  exact ⟨hp.1,hp.2⟩

end NeighborhoodProduct

#print axioms ClosedLayerGluing.diagonal_closed
#print axioms ClosedLayerGluing.closed_cut_point_finite
#print axioms NeighborhoodProduct.finite_product_observers
