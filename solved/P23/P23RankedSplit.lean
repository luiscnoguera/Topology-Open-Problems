import Mathlib

namespace RankedSplitDomains
open Set
variable {I : Type*}

/-- Among finitely many levels, one retains endpoints arbitrarily near the infimum. -/
theorem near_some_level (r : I → ℕ) (b : I → ℝ) (v : ℝ) (N : ℕ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ i, r i ≤ N ∧ b i < v + ε) :
    ∃ n, ∀ ε : ℝ, 0 < ε → ∃ i, r i = n ∧ b i < v + ε := by
  classical
  induction N with
  | zero =>
    refine ⟨0, ?_⟩
    intro ε he
    obtain ⟨i, hi, hb⟩ := h ε he
    exact ⟨i, by omega, hb⟩
  | succ N ih =>
    by_cases ht : ∀ ε : ℝ, 0 < ε → ∃ i, r i = N + 1 ∧ b i < v + ε
    · exact ⟨N + 1, ht⟩
    · push_neg at ht
      obtain ⟨δ, hδ, hno⟩ := ht
      apply ih
      intro ε he
      obtain ⟨i, hi, hb⟩ := h (min ε δ) (lt_min he hδ)
      have hn : r i ≠ N + 1 := by
        intro hn
        have h₁ := hno i hn
        linarith [min_le_right ε δ]
      exact ⟨i, by omega, lt_of_lt_of_le hb (add_le_add_left (min_le_left ε δ) v)⟩

def RightClosed (G K : ℕ → Set ℝ) : Prop :=
  ∀ n x, x ∈ G n →
    (∀ ε : ℝ, 0 < ε → ∃ y ∈ K n, x ≤ y ∧ y < x + ε) → x ∈ K n

/-- This is the bounded-level part of the intersection lemma in the manuscript.
The containment and diameter certificate survive with the same retained rank. -/
theorem retained_rank (r : I → ℕ) (a b : I → ℝ) (u v : ℝ)
    (G K : ℕ → Set ℝ) (d : ℕ → ℝ) (N : ℕ)
    (hbound : ∀ i, r i ≤ N) (hu : ∀ i, a i ≤ u) (hv : ∀ i, v ≤ b i)
    (huv : u ≤ v) (hnear : ∀ ε : ℝ, 0 < ε → ∃ i, b i < v + ε)
    (hcell : ∀ i, Icc (a i) (b i) ⊆ G (r i))
    (hend : ∀ i, b i ∈ K (r i)) (hwidth : ∀ i, b i - a i < d (r i))
    (hclosed : RightClosed G K) :
    ∃ n, v ∈ K n ∧ Icc u v ⊆ G n ∧ v - u < d n := by
  obtain ⟨n, hn⟩ := near_some_level r b v N (fun ε he => by
    obtain ⟨i, hi⟩ := hnear ε he
    exact ⟨i, hbound i, hi⟩)
  obtain ⟨j, hj, _⟩ := hn 1 (by norm_num)
  have hsub : Icc u v ⊆ G n := by
    intro x hx
    have h := hcell j ⟨(hu j).trans hx.1, hx.2.trans (hv j)⟩
    simpa [hj] using h
  refine ⟨n, hclosed n v (hsub ⟨huv, le_rfl⟩) ?_, hsub, ?_⟩
  · intro ε he
    obtain ⟨i, hi, hb⟩ := hn ε he
    exact ⟨b i, by simpa [hi] using hend i, hv i, hb⟩
  · have h := hwidth j
    rw [hj] at h
    linarith [hu j, hv j]

/-- Unbounded levels force zero width and membership in every open stage.
The shrinking-budget assumption is explicit, rather than replaced by an axiom. -/
theorem unbounded_rank (r : I → ℕ) (a b : I → ℝ) (u v : ℝ)
    (G : ℕ → Set ℝ) (d : ℕ → ℝ)
    (hunbound : ∀ n, ∃ i, n ≤ r i)
    (hu : ∀ i, a i ≤ u) (hv : ∀ i, v ≤ b i) (huv : u ≤ v)
    (hcell : ∀ i, Icc (a i) (b i) ⊆ G (r i))
    (hwidth : ∀ i, b i - a i < d (r i))
    (hG : Antitone G)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ n, ∀ m, n ≤ m → d m ≤ ε) :
    u = v ∧ v ∈ ⋂ n, G n := by
  constructor
  · by_contra hne
    have hpos : 0 < v - u := sub_pos.mpr (lt_of_le_of_ne huv hne)
    obtain ⟨n, hn⟩ := hsmall (v-u) hpos
    obtain ⟨i, hi⟩ := hunbound n
    linarith [hu i, hv i, hwidth i, hn (r i) hi]
  · apply mem_iInter.mpr
    intro n
    obtain ⟨i, hi⟩ := hunbound n
    exact hG hi (hcell i ⟨(hu i).trans huv, hv i⟩)

/-- The concrete reciprocal precision budgets tend to zero. -/
theorem reciprocal_budget :
    ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, ∀ m : ℕ, n ≤ m →
      (1 : ℝ) / ((m : ℝ) + 1) ≤ ε := by
  intro ε he
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
  refine ⟨n, ?_⟩
  intro m hm
  have hnm : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hp : 0 < (m : ℝ) + 1 := by positivity
  have hprod : 1 < (n : ℝ) * ε := (div_lt_iff₀ he).mp hn
  have hle := mul_le_mul_of_nonneg_right hnm he.le
  apply (div_le_iff₀ hp).mpr
  nlinarith

/-- Combine the exhaustive alternatives; this is the real-coordinate core of
the manuscript's preservation of intersections of information intervals. -/
theorem ranked_intersection (r : I → ℕ) (a b : I → ℝ) (u v : ℝ)
    (G K : ℕ → Set ℝ)
    (hu : ∀ i, a i ≤ u) (hv : ∀ i, v ≤ b i) (huv : u ≤ v)
    (hnear : ∀ ε : ℝ, 0 < ε → ∃ i, b i < v + ε)
    (hcell : ∀ i, Icc (a i) (b i) ⊆ G (r i))
    (hend : ∀ i, b i ∈ K (r i))
    (hwidth : ∀ i, b i - a i < 1 / ((r i : ℝ) + 1))
    (hclosed : RightClosed G K) (hG : Antitone G) :
    (u = v ∧ v ∈ ⋂ n, G n) ∨
      ∃ n, v ∈ K n ∧ Icc u v ⊆ G n ∧ v - u < 1 / ((n : ℝ) + 1) := by
  by_cases hb : ∃ N : ℕ, ∀ i, r i ≤ N
  · obtain ⟨N, hN⟩ := hb
    exact Or.inr (retained_rank r a b u v G K (fun n => 1 / ((n : ℝ)+1))
      N hN hu hv huv hnear hcell hend hwidth hclosed)
  · push_neg at hb
    exact Or.inl (unbounded_rank r a b u v G (fun n => 1 / ((n : ℝ)+1))
      (fun n => by obtain ⟨i, hi⟩ := hb n; exact ⟨i, hi.le⟩)
      hu hv huv hcell hwidth hG reciprocal_budget)

#print axioms near_some_level
#print axioms retained_rank
#print axioms unbounded_rank
#print axioms reciprocal_budget
#print axioms ranked_intersection
end RankedSplitDomains
