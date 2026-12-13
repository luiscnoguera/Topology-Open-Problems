import Mathlib

namespace TraceTest
open Set
variable {X I : Type*}

theorem closed_pair_transfer (h : I → X → ℝ) (f : X → ℝ) (x y : X) (r : ℝ)
    (ht : f ∈ closure (range h)) (bound : ∀ i, |h i x - h i y| ≤ r) :
    |f x - f y| ≤ r := by
  have hc : IsClosed {g : X → ℝ | |g x - g y| ≤ r} :=
    isClosed_le ((continuous_apply x).sub (continuous_apply y)).abs continuous_const
  exact closure_minimal (by rintro _ ⟨i,rfl⟩; exact bound i) hc ht

theorem dense_pair_transfer [TopologicalSpace X] (D U : Set X)
    (hU : IsOpen U) (hd : Dense D) (f : X → ℝ) (hf : Continuous f)
    (r : ℝ) (hb : ∀ x ∈ U ∩ D, ∀ y ∈ U ∩ D, |f x - f y| ≤ r) :
    ∀ x ∈ U, ∀ y ∈ U, |f x - f y| ≤ r := by
  have h : U ⊆ closure (U ∩ D) := by
    intro x hx
    rw [mem_closure_iff]
    intro V hV hxV
    obtain ⟨z, hz, hzD⟩ := (mem_closure_iff.mp (hd x)) (V ∩ U) (hV.inter hU) ⟨hxV, hx⟩
    exact ⟨z,hz.1,hz.2,hzD⟩
  intro x hx y hy
  have hc : IsClosed {z | |f z - f y| ≤ r} :=
    isClosed_le (hf.sub continuous_const).abs continuous_const
  refine closure_minimal ?_ hc (h hx)
  intro z hz
  have hc' : IsClosed {w | |f z - f w| ≤ r} :=
    isClosed_le (continuous_const.sub hf).abs continuous_const
  exact closure_minimal (fun w hw => hb z hz w hw) hc' (h hy)

theorem diagonal_lift [TopologicalSpace X] (S : I → Set X) (k : ℕ)
    (cover : ∀ F : Set X, IsCompact F → ∃ i, Disjoint F (S i))
    (A : Fin k → Set X) (ha : ∀ j, IsCompact (A j)) :
    ∃ i, ∀ j, Disjoint (A j) (S i) := by
  obtain ⟨i,hi⟩ := cover (⋃ j, A j) (isCompact_iUnion ha)
  exact ⟨i,fun j => hi.mono_left (Set.subset_iUnion A j)⟩

theorem split_trace {B : Type*} [BooleanAlgebra B] (a : ℕ → B) (S : Set ℕ)
    (h : Pairwise (fun i j => Disjoint (a i) (a j))) (b : B)
    (join : IsLUB (a '' S) b) (j : ℕ) (hj : j ∉ S) :
    ∀ z, (∀ i ∈ S, a i ≤ z) → b ≤ z ∧ ∀ i ∈ S, Disjoint (a j) (a i) := by
  intro z hz
  constructor
  · apply join.2
    rintro _ ⟨i,hi,rfl⟩
    exact hz i hi
  · exact fun i hi => h (by rintro rfl; exact hj hi)

theorem threshold_bound (m : ℕ) (p q : ℕ → ℝ) (δ x y : ℝ)
    (hx : x ≤ 1 + ∑ i ∈ Finset.range m, p i)
    (hy : (∑ i ∈ Finset.range m, q i) ≤ y + 1)
    (h : ∀ i < m, p i ≤ q i + δ) :
    x - y ≤ 2 + (m : ℝ) * δ := by
  have hs : (∑ i ∈ Finset.range m, p i) ≤ ∑ i ∈ Finset.range m, (q i + δ) :=
    Finset.sum_le_sum (fun i hi => h i (Finset.mem_range.mp hi))
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
  linarith
#print axioms closed_pair_transfer
#print axioms dense_pair_transfer
#print axioms diagonal_lift
#print axioms split_trace
#print axioms threshold_bound
end TraceTest
