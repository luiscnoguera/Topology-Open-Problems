import Mathlib

open Filter Set
open scoped Topology

namespace P1144CompactExclusion

variable {X : Type*} [MetricSpace X]

def UpperConverges (W : ℕ → Set X) (Z : Set X) : Prop :=
  ∀ (i : ℕ → ℕ), StrictMono i → ∀ u : ℕ → X,
    (∀ n, u n ∈ W (i n)) →
    ∃ z ∈ Z, ∃ j : ℕ → ℕ, StrictMono j ∧ Tendsto (u ∘ j) atTop (𝓝 z)

theorem eventually_avoids_closed (W : ℕ → Set X) (Z F : Set X)
    (h : UpperConverges W Z) (hF : IsClosed F) (hd : Disjoint F Z) :
    ∀ᶠ n in atTop, Disjoint (W n) F := by
  classical
  by_contra hn
  have hf : ∃ᶠ n in atTop, ¬ Disjoint (W n) F := by
    change ¬ (∀ᶠ n in atTop, ¬ ¬ Disjoint (W n) F)
    simpa only [not_not] using hn
  obtain ⟨i, hi, hm⟩ := Filter.extraction_of_frequently_atTop hf
  have hx : ∀ n, ∃ x, x ∈ W (i n) ∧ x ∈ F := by
    intro n
    have hn' := hm n
    rw [Set.disjoint_left] at hn'
    push_neg at hn'
    exact hn'
  choose u hu huf using hx
  obtain ⟨z, hz, j, _, ht⟩ := h i hi u hu
  have hzF : z ∈ F := hF.mem_of_tendsto ht
    (Eventually.of_forall fun n => huf (j n))
  exact Set.disjoint_left.mp hd hzF hz

theorem upper_of_closed_exclusion [CompactSpace X]
    (W : ℕ → Set X) (Z : Set X) (hZ : IsClosed Z)
    (h : ∀ F : Set X, IsClosed F → Disjoint F Z →
      ∀ᶠ n in atTop, Disjoint (W n) F) :
    UpperConverges W Z := by
  intro i hi u hu
  have hseq : IsSeqCompact (Set.univ : Set X) := isCompact_univ.isSeqCompact
  obtain ⟨z, _, j, hj, ht⟩ := hseq (x := u) (fun _ => Set.mem_univ _)
  refine ⟨z, ?_, j, hj, ht⟩
  by_contra hn
  have hop : IsOpen Zᶜ := hZ.isOpen_compl
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hop z hn
  let F : Set X := Metric.closedBall z (r/2)
  have hd : Disjoint F Z := by
    rw [Set.disjoint_left]
    intro x hx hz
    have hdist : dist x z ≤ r/2 := hx
    have hb : x ∈ Metric.ball z r := by
      change dist x z < r
      linarith
    exact (hsub hb) hz
  have he := h F Metric.isClosed_closedBall hd
  have he' : ∀ᶠ n in atTop, Disjoint (W (i (j n))) F :=
    (hi.tendsto_atTop.comp hj.tendsto_atTop).eventually he
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp he'
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp ht (r/2) (by linarith)
  let n := max N M
  have hm : dist (u (j n)) z < r/2 := hM n (le_max_right N M)
  have hf : u (j n) ∈ F := hm.le
  exact Set.disjoint_left.mp (hN n (le_max_left N M)) (hu (j n)) hf

theorem compact_upper_iff [CompactSpace X] (W : ℕ → Set X)
    (Z : Set X) (hZ : IsClosed Z) :
    UpperConverges W Z ↔
      ∀ F : Set X, IsClosed F → Disjoint F Z →
        ∀ᶠ n in atTop, Disjoint (W n) F := by
  constructor
  · intro h F hF hd
    exact eventually_avoids_closed W Z F h hF hd
  · exact upper_of_closed_exclusion W Z hZ

#print axioms eventually_avoids_closed
#print axioms upper_of_closed_exclusion
#print axioms compact_upper_iff

end P1144CompactExclusion
