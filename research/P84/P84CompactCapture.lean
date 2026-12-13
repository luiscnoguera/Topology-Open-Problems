import Mathlib

open Set Filter Topology

namespace P84CompactCapture

theorem label_limit_cluster {X Y : Type*} [TopologicalSpace X] [T1Space X]
    [TopologicalSpace Y] {f : X → Y} {v : ℕ → X} {y : Y}
    (hf : IsClosedMap f) (hy : Tendsto (f ∘ v) atTop (𝓝 y))
    (hmiss : ∀ n, f (v n) ≠ y) :
    ∃ x, f x = y ∧ MapClusterPt x atTop v := by
  have hsub : range (f ∘ v) ⊆ f '' closure (range v) := by
    rintro _ ⟨i, rfl⟩
    exact ⟨v i, subset_closure ⟨i, rfl⟩, rfl⟩
  have hycl : y ∈ closure (range (f ∘ v)) :=
    mem_closure_of_tendsto hy (Eventually.of_forall fun i => ⟨i, rfl⟩)
  obtain ⟨x, hx, hxy⟩ := closure_minimal hsub (hf _ isClosed_closure) hycl
  refine ⟨x, hxy, mapClusterPt_iff_frequently.mpr ?_⟩
  intro U hU
  rw [frequently_atTop]
  intro N
  let I : Set ℕ := {i | i < N}
  have hI : (v '' I).Finite := (finite_lt_nat N).image v
  have hxi : x ∉ v '' I := by
    rintro ⟨i, _, hi⟩
    exact hmiss i ((congrArg f hi).trans hxy)
  have hs : range v ⊆ v '' I ∪ closure (v '' Ici N) := by
    rintro _ ⟨i, rfl⟩
    rcases lt_or_ge i N with hi | hi
    · exact Or.inl ⟨i, hi, rfl⟩
    · exact Or.inr (subset_closure ⟨i, hi, rfl⟩)
  have hxt : x ∈ closure (v '' Ici N) :=
    (closure_minimal hs (hI.isClosed.union isClosed_closure) hx).resolve_left hxi
  rw [mem_closure_iff_nhds] at hxt
  obtain ⟨z, hzU, i, hi, rfl⟩ := hxt U hU
  exact ⟨i, hi, hzU⟩

theorem label_limit_subsequence {X Y : Type*} [MetricSpace X]
    [TopologicalSpace Y] {f : X → Y} {v : ℕ → X} {y : Y}
    (hf : IsClosedMap f) (hy : Tendsto (f ∘ v) atTop (𝓝 y))
    (hmiss : ∀ n, f (v n) ≠ y) :
    ∃ (x : X) (φ : ℕ → ℕ), f x = y ∧ StrictMono φ ∧
      Tendsto (v ∘ φ) atTop (𝓝 x) := by
  obtain ⟨x, hxy, hcl⟩ := label_limit_cluster hf hy hmiss
  obtain ⟨φ, hφ, hlim⟩ := TopologicalSpace.FirstCountableTopology.tendsto_subseq hcl
  exact ⟨x, φ, hxy, hφ, hlim⟩

theorem closed_if_missing_labels_are_recovered {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [SequentialSpace Y]
    {f : X → Y}
    (hrecover : ∀ {u : ℕ → X} {y : Y},
      Tendsto (f ∘ u) atTop (𝓝 y) → (∀ n, f (u n) ≠ y) →
      ∃ x, x ∈ closure (range u) ∧ f x = y) :
    IsClosedMap f := by
  intro A hA
  apply IsSeqClosed.isClosed
  intro v y hv hlim
  by_contra hnot
  choose u hu hfu using hv
  have he : f ∘ u = v := funext hfu
  have hmiss : ∀ n, f (u n) ≠ y := fun n hn => hnot ⟨u n, hu n, hn⟩
  obtain ⟨x, hx, hxy⟩ := hrecover (he ▸ hlim) hmiss
  exact hnot ⟨x, closure_minimal (range_subset_iff.mpr hu) hA hx, hxy⟩

#print axioms label_limit_cluster
#print axioms label_limit_subsequence
#print axioms closed_if_missing_labels_are_recovered
end P84CompactCapture
