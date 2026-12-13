import NodecTransfer

open Set Filter Topology

namespace M1411
set_option autoImplicit false
set_option warningAsError true

variable {X Y : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y]

/-- A discrete subset of an embedded copy pulls back to a closed subset
of the crowded nodec source. -/
theorem discrete_pullback_closed (hc : M1414.Crowded X) (hn : M1414.Nodec X)
    {f : X → Y} (hf : IsEmbedding f) (S : Set Y) [DiscreteTopology S] :
    IsClosed (f ⁻¹' S) := by
  apply M1414.discrete_closed hc hn
  intro x hx
  let s : S := ⟨f x, hx⟩
  have ho : IsOpen ({s} : Set S) := isOpen_discrete _
  obtain ⟨U,hU,he⟩ := isOpen_induced_iff.mp ho
  have hsU : s ∈ (Subtype.val : S → Y) ⁻¹' U := by
    rw [he]
    exact mem_singleton _
  refine ⟨f ⁻¹' U,hU.preimage hf.continuous,hsU,?_⟩
  intro y hy
  have hy' : (⟨f y,hy.2⟩ : S) ∈ (Subtype.val : S → Y) ⁻¹' U := hy.1
  rw [he] at hy'
  exact mem_singleton_iff.mpr (hf.injective
    (congrArg Subtype.val (mem_singleton_iff.mp hy')))

/-- A Frechet-Urysohn subset of the embedded copy is discrete. -/
theorem frechet_discrete (hc : M1414.Crowded X) (hn : M1414.Nodec X)
    {f : X → Y} (hf : IsEmbedding f) (S : Set Y) (hS : S ⊆ range f)
    [FrechetUrysohnSpace S] : ∀ s : S, IsOpen ({s} : Set S) := by
  classical
  intro s
  by_contra hnot
  have hcl : s ∈ closure ({s} : Set S)ᶜ := by
    rw [closure_compl]
    intro hx
    have he : interior ({s} : Set S) = {s} :=
      interior_subset.antisymm (singleton_subset_iff.mpr hx)
    exact hnot (he ▸ isOpen_interior)
  obtain ⟨u,hu,ht⟩ := mem_closure_iff_seq_limit.mp hcl
  obtain ⟨x,hx⟩ := hS s.property
  have hE : ∀ n, ∃ z, f z = (u n : Y) := fun n => hS (u n).property
  choose v hv using hE
  have hconv : Tendsto (fun n => (u n : Y)) atTop (𝓝 (s : Y)) :=
    continuous_subtype_val.continuousAt.tendsto.comp ht
  have he : f ∘ v = fun n => (u n : Y) := funext hv
  have hconv' : Tendsto v atTop (𝓝 x) := hf.tendsto_nhds_iff.mpr (by
    rw [he,hx]
    exact hconv)
  exact M1414.no_external_sequence hc hn v x hconv' (fun n hn' =>
    hu n (mem_singleton_iff.mpr (Subtype.ext (by rw [← hv n,hn',hx]))))

/-- The same punctured embedded copy refutes both discrete and
metrizable (indeed Frechet-Urysohn) closure witnesses. -/
theorem embedded_no_discrete (hc : M1414.Crowded X) (hn : M1414.Nodec X)
    {f : X → Y} (hf : IsEmbedding f) (x : X) :
    f x ∈ closure (f '' ({x} : Set X)ᶜ) ∧
    ¬ ∃ S : Set Y, S ⊆ f '' ({x} : Set X)ᶜ ∧
      DiscreteTopology S ∧ f x ∈ closure S := by
  constructor
  · have h := (M1414.no_frechet_witness hc hn x).1
    rw [hf.closure_eq_preimage_closure_image] at h
    exact h
  · rintro ⟨S,hS,hD,hcl⟩
    letI : DiscreteTopology S := hD
    have hclosed := discrete_pullback_closed hc hn hf S
    have hEq : f '' (f ⁻¹' S) = S :=
      image_preimage_eq_of_subset (hS.trans (image_subset_range _ _))
    have hx : x ∈ closure (f ⁻¹' S) := by
      rw [hf.closure_eq_preimage_closure_image,hEq]
      exact hcl
    rw [hclosed.closure_eq] at hx
    obtain ⟨z,hz,he⟩ := hS hx
    exact hz (mem_singleton_iff.mpr (hf.injective he))

theorem embedded_no_frechet (hc : M1414.Crowded X) (hn : M1414.Nodec X)
    {f : X → Y} (hf : IsEmbedding f) (x : X) :
    f x ∈ closure (f '' ({x} : Set X)ᶜ) ∧
    ¬ ∃ S : Set Y, S ⊆ f '' ({x} : Set X)ᶜ ∧
      FrechetUrysohnSpace S ∧ f x ∈ closure S := by
  refine ⟨(embedded_no_discrete hc hn hf x).1,?_⟩
  rintro ⟨S,hS,hF,hcl⟩
  letI : FrechetUrysohnSpace S := hF
  have hD : DiscreteTopology S := discreteTopology_iff_isOpen_singleton.mpr
    (frechet_discrete hc hn hf S (hS.trans (image_subset_range _ _)))
  exact (embedded_no_discrete hc hn hf x).2 ⟨S,hS,hD,hcl⟩

#print axioms discrete_pullback_closed
#print axioms frechet_discrete
#print axioms embedded_no_discrete
#print axioms embedded_no_frechet
end M1411
