import Mathlib

open Set Filter Topology
namespace CompactExceptionalRepair
universe u v
variable {X : Type u} [TopologicalSpace X]

/-- At a first-countable point, countably many labels that catch arbitrarily
late terms of every convergent sequence already give a finite-union
neighborhood. Apply in the compact metrizable test space, not in the ambient. -/
theorem finite_prefix_neighborhood [FirstCountableTopology X] (x : X) (A : ℕ → Set X)
    (hcatch : ∀ g : ℕ → X, Tendsto g atTop (𝓝 x) →
      ∃ i, ∀ N, ∃ n ≥ N, g n ∈ A i) :
    ∃ k, (⋃ i ∈ Finset.range (k+1), A i) ∈ 𝓝 x := by
  classical
  by_contra! hn
  obtain ⟨V,hV,hAnti⟩ := (𝓝 x).exists_antitone_basis
  have hav : ∀ k, ∃ y ∈ V k, y ∉ ⋃ i ∈ Finset.range (k+1), A i := by
    intro k
    by_contra! h
    have hv : V k ∈ 𝓝 x := hV.mem_iff.mpr ⟨k,trivial,subset_rfl⟩
    exact hn k (mem_of_superset hv (fun y hy => h y hy))
  choose g hg hnot using hav
  have hconv : Tendsto g atTop (𝓝 x) := by
    apply tendsto_def.mpr
    intro S hS
    obtain ⟨k,_,hk⟩ := hV.mem_iff.mp hS
    exact eventually_atTop.mpr ⟨k,fun n hkn => hk (hAnti hkn (hg n))⟩
  obtain ⟨i,hi⟩ := hcatch g hconv
  obtain ⟨n,hnI,hni⟩ := hi i
  exact hnot n (mem_iUnion₂.mpr ⟨i,Finset.mem_range.mpr (by omega),hni⟩)

/-- Repair after trimming: protect the exceptional part by the interiors
of finitely many closed correction labels, then cut every other closed
piece down to one common closed residual disjoint from B. -/
theorem finite_closed_repair {J : Type v} (F G : Finset J)
    (B : Set X) (old repair : J → Set X)
    (hOld : ∀ j ∈ F, IsClosed (old j))
    (hcover : ⋃ j ∈ F, old j = univ)
    (hB : B ⊆ interior (⋃ j ∈ G, repair j)) :
    ∃ R : Set X, IsClosed R ∧ Disjoint R B ∧
      (∀ j ∈ F, IsClosed (R ∩ old j) ∧ R ∩ old j ⊆ old j \ B) ∧
      (⋃ j ∈ F, (R ∩ old j)) ∪ (⋃ j ∈ G, repair j) = univ := by
  let R := (interior (⋃ j ∈ G, repair j))ᶜ
  have hr : IsClosed R := isOpen_interior.isClosed_compl
  have hdis : Disjoint R B := Set.disjoint_left.mpr (fun _ hx hb => hx (hB hb))
  refine ⟨R,hr,hdis,fun j hj => ⟨hr.inter (hOld j hj),?_⟩,?_⟩
  · intro x hx
    exact ⟨hx.2,fun hb => Set.disjoint_left.mp hdis hx.1 hb⟩
  · apply eq_univ_of_forall
    intro x
    by_cases hx : x ∈ R
    · left
      have hu : x ∈ ⋃ j ∈ F, old j := by rw [hcover]; trivial
      obtain ⟨j,hj,hxj⟩ := mem_iUnion₂.mp hu
      exact mem_iUnion₂.mpr ⟨j,hj,hx,hxj⟩
    · right
      apply interior_subset
      by_contra hn
      exact hx hn

/-- The dense-point budget works on genuine finite closed refinements;
one may discard every label missing the chosen dense set. -/
theorem dense_prune_closed_cover {J : Type v} (F : Finset J)
    (D : Set X) (hd : Dense D) (P C : J → Set X)
    (hC : ∀ j ∈ F, IsClosed (C j)) (hsub : ∀ j ∈ F, C j ⊆ P j)
    (hcover : ⋃ j ∈ F, C j = univ) :
    ∃ G : Finset J, G ⊆ F ∧ (∀ j ∈ G, (P j ∩ D).Nonempty) ∧ ⋃ j ∈ G, C j = univ := by
  classical
  let G := F.filter (fun i => (P i ∩ D).Nonempty)
  have hGF : G ⊆ F := Finset.filter_subset ..
  refine ⟨G,hGF,fun j hj => (Finset.mem_filter.mp hj).2,?_⟩
  have hc : IsClosed (⋃ j ∈ G, C j) := isClosed_biUnion_finset (fun j hj => hC j (hGF hj))
  have hD : D ⊆ ⋃ j ∈ G, C j := by
    intro x hx
    have hxF : x ∈ ⋃ j ∈ F, C j := by rw [hcover]; trivial
    obtain ⟨j,hj,hxj⟩ := mem_iUnion₂.mp hxF
    exact mem_iUnion₂.mpr ⟨j,Finset.mem_filter.mpr ⟨hj,x,hsub j hj hxj,hx⟩,hxj⟩
  apply eq_univ_of_forall
  intro x
  exact closure_minimal hD hc (hd x)

#print axioms dense_prune_closed_cover
#print axioms finite_prefix_neighborhood
#print axioms finite_closed_repair
end CompactExceptionalRepair
