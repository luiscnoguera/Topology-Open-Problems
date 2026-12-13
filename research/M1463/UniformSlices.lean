import Mathlib
open Set Topology
namespace UniformSlices

theorem restrictPullback {X M ι : Type*} [TopologicalSpace X] [TopologicalSpace M]
    (p : X → M) (hp : Continuous p) (B : ι → Set M)
    (hB : LocallyFinite B) (W : Set X) :
    LocallyFinite (fun i => W ∩ p ⁻¹' B i) := by
  exact (hB.preimage_continuous hp).subset (fun i => inter_subset_right)

theorem exteriorGap (a b c : ℝ) (e : ℝ)
    (ha : 3*e < |a|) (hab : |a-b| ≤ e) (hc : |c| ≤ e) :
    e < |b-c| := by
  have h1 : |a| ≤ |a-b| + |b| := by
    calc
      |a| = |(a-b)+b| := by ring_nf
      _ ≤ _ := abs_add_le _ _
  have h2 : |b| ≤ |b-c| + |c| := by
    calc
      |b| = |(b-c)+c| := by ring_nf
      _ ≤ _ := abs_add_le _ _
  linarith

theorem sliceRefinement {X M : Type*} [PseudoMetricSpace M]
    (p : X → M) (W U : Set X) (x : X) (e : ℝ)
    (hx : x ∈ W) (hgap : ∀ z ∈ W, z ∉ U → e ≤ dist (p z) (p x))
    (B : Set M) (hB : p x ∈ B) (hsub : B ⊆ Metric.ball (p x) e) :
    x ∈ W ∩ p ⁻¹' B ∧ W ∩ p ⁻¹' B ⊆ U := by
  refine ⟨⟨hx,hB⟩,?_⟩
  intro z hz
  by_contra hn
  have hl := hgap z hz.1 hn
  have hu : dist (p z) (p x) < e := Metric.mem_ball.mp (hsub hz.2)
  exact (not_lt_of_ge hl) hu

end UniformSlices
#print axioms UniformSlices.restrictPullback
#print axioms UniformSlices.exteriorGap
#print axioms UniformSlices.sliceRefinement
