import JointRankDescent
import ResidualCompetitors
import CompactWeakProducts

namespace PairContactRecovery
open Set Filter Topology WeakBaseTransfer CompactFiberStationarity
  VietorisFiberRecovery UpperRankRecovery ResidualCompetitors JointRankDescent
  CompactWeakProducts
universe u v
variable {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
variable {Y : Type v} [TopologicalSpace Y] [T2Space Y]

abbrev PairDomain (f : X → Y) := {p : X × X | f p.1 = f p.2}
def pairMap (f : X → Y) (p : PairDomain f) : Y := f p.val.1

omit [CompactSpace X] [T2Space X] [T2Space Y] in
theorem pair_map_continuous (f : X → Y) (hf : Continuous f) :
    Continuous (pairMap f) := hf.comp (continuous_fst.comp continuous_subtype_val)

omit [TopologicalSpace X] [CompactSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y] in
theorem pair_map_surjective (f : X → Y) (hs : Function.Surjective f) :
    Function.Surjective (pairMap f) := by
  intro y
  obtain ⟨x,hx⟩ := hs y
  exact ⟨⟨(x,x),rfl⟩,hx⟩

omit [TopologicalSpace X] [CompactSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y] in
/-- Exact joint contact formula for the actual pair fiber. -/
theorem pair_rectangle_image (f : X → Y) (U V : Set X) :
    pairMap f '' (Subtype.val ⁻¹' (U ×ˢ V) : Set (PairDomain f)) =
      (f '' U) ∩ (f '' V) := by
  ext y
  constructor
  · rintro ⟨p,hp,hpy⟩
    exact ⟨⟨p.val.1,hp.1,hpy⟩,⟨p.val.2,hp.2,p.property.symm.trans hpy⟩⟩
  · rintro ⟨⟨x,hx,hxy⟩,⟨w,hw,hwy⟩⟩
    exact ⟨⟨(x,w),hxy.trans hwy.symm⟩,⟨hx,hw⟩,hxy⟩

omit [CompactSpace X] [T2Space X] [T2Space Y] in
theorem pair_map_open (f : X → Y) (ho : IsOpenMap f) :
    IsOpenMap (pairMap f) := by
  intro O hO
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  obtain ⟨p,hp,hpy⟩ := hy
  obtain ⟨W,hW,he⟩ := isOpen_induced_iff.mp hO
  have hpW : p.val ∈ W := by
    change p ∈ Subtype.val ⁻¹' W
    rw [he]
    exact hp
  obtain ⟨U,V,hU,hV,hu,hv,hsub⟩ := (isOpen_prod_iff.mp hW) p.val.1 p.val.2 hpW
  have hmem : y ∈ f '' U ∩ f '' V :=
    ⟨⟨p.val.1,hu,hpy⟩,⟨p.val.2,hv,p.property.symm.trans hpy⟩⟩
  apply mem_of_superset (((ho U hU).inter (ho V hV)).mem_nhds hmem)
  rw [← pair_rectangle_image]
  apply image_mono
  intro z hz
  rw [← he]
  exact hsub hz

omit [T2Space X] in
theorem pair_domain_compact (f : X → Y) (hf : Continuous f) :
    CompactSpace (PairDomain f) :=
  isCompact_iff_compactSpace.mp
    ((isClosed_eq (hf.comp continuous_fst) (hf.comp continuous_snd)).isCompact :
      IsCompact {p : X × X | f p.1 = f p.2})

omit [T2Space X] in
theorem pair_map_closed (f : X → Y) (hf : Continuous f) :
    IsClosedMap (pairMap f) := by
  letI := pair_domain_compact f hf
  intro C hC
  exact (hC.isCompact.image (pair_map_continuous f hf)).isClosed

/-- A joint rank really depends on both centers. The union is not
assumed to factor into two independent unions. -/
def JointRanks (B : CountableWeakBase X) (f : X → Y) (y : Y)
    (r : PairDomain f → ℕ) : Set (PairDomain f) :=
  ⋃ p ∈ (pairMap f) ⁻¹' {y}, {w |
    w.val.1 ∈ B.sets p.val.1 (r p) ∧ w.val.2 ∈ B.sets p.val.2 (r p)}

theorem joint_rank_stationary (B : CountableWeakBase X) (f : X → Y)
    (hf : Continuous f) (y : Y) (r : PairDomain f → ℕ) :
    Stationary ((pairMap f) ⁻¹' {y}) (JointRanks B f y r) := by
  letI := pair_domain_compact f hf
  let D := compact_fiber_product_weak_base B B Y f f hf hf
  have hF : (pairMap f) ⁻¹' {y} ⊆ JointRanks B f y r := by
    intro p hp
    exact mem_iUnion₂.mpr ⟨p,hp,B.center _ _,B.center _ _⟩
  apply (stationary_iff_hit D _ _ hF).mpr
  intro p hp g hg
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (weakset_sequential D.toWeakBase p _ ⟨r p,rfl⟩ g hg)
  exact ⟨g N,⟨N,rfl⟩,mem_iUnion₂.mpr ⟨p,hp,hN N le_rfl⟩⟩

/-- Joint tests have no greater upper-fiber exclusion power than
individual variable ranks, including the raw, unclosed observations. -/
theorem joint_rank_dominated (B : CountableWeakBase X) (f : X → Y)
    (hf : Continuous f) (y : Y) (r : PairDomain f → ℕ) :
    ∃ k : X → ℕ, SourceRanks B (f ⁻¹' {y}) k ⊆
      f ⁻¹' FiberContained (pairMap f) (JointRanks B f y r) := by
  letI := pair_domain_compact f hf
  let D := compact_fiber_product_weak_base B B Y f f hf hf
  apply upper_transfer_actual B D f (pairMap f) hf (pair_map_continuous f hf) y
  · intro p hp
    exact mem_iUnion₂.mpr ⟨p,hp,B.center _ _,B.center _ _⟩
  · exact joint_rank_stationary B f hf y r

omit [CompactSpace X] [T2Space X] [T2Space Y] in
/-- Actual open complement descent and membership of the competitor. -/
theorem pair_exclusion_open (f : X → Y) (hf : Continuous f)
    (ho : IsOpenMap f) (A : Set (PairDomain f)) (hA : IsClosed A)
    (x : X) (p : PairDomain f) (he : pairMap f p = f x) (hp : p ∉ A) :
    IsOpen (f ⁻¹' (pairMap f '' Aᶜ)) ∧ x ∈ f ⁻¹' (pairMap f '' Aᶜ) :=
  ⟨((pair_map_open f ho) _ hA.isOpen_compl).preimage hf,⟨p,hp,he⟩⟩

section Tree
variable [RegularSpace Y]

/-- Add countably many genuine open contacts to the SAME stationary
residual before extracting a competing sequence. -/
theorem residual_all_contacts (B : CountableWeakBase X)
    (f : X → Y) (hf : Continuous f) (ho : IsOpenMap f)
    (hc : IsClosedMap f) (hs : Function.Surjective f)
    (y : Y) (hbad : Failure f y)
    (C : ℕ → Set X) (hC : Admissible f y C)
    (O : ℕ → Set X) (hO : ∀ n, IsOpen (O n))
    (hcontact : ∀ n, y ∈ f '' O n) :
    ∃ g : ℕ → Y, Tendsto g atTop (𝓝 y) ∧ (∀ j, g j ≠ y) ∧
      (∀ j n, g j ∈ FiberContained f (C n)) ∧
      ∀ j n, g j ∈ f '' O n := by
  classical
  choose D hDn hDc hDO using fun n =>
    exists_mem_nhds_isClosed_subset ((ho _ (hO n)).mem_nhds (hcontact n))
  let E (n : ℕ) := C n ∩ f ⁻¹' D n
  have hF : ∀ n, f ⁻¹' {y} ⊆ E n := by
    intro n x hx
    refine ⟨hC.2.1 n hx,?_⟩
    change f x ∈ D n
    have he : f x = y := hx
    rw [he]
    exact mem_of_mem_nhds (hDn n)
  have hE : Admissible f y E := by
    refine ⟨fun n => (hC.1 n).inter ((hDc n).preimage hf),hF,?_⟩
    intro n
    apply (stationary_iff_hit B _ _ (hF n)).mpr
    intro x hx g hg
    have hfg : Tendsto (f ∘ g) atTop (𝓝 y) := by
      have he : f x = y := hx
      rw [← he]
      exact hf.continuousAt.tendsto.comp hg
    have heC := stationary_upper_eventual B f hf y (C n)
      (hC.2.1 n) (hC.2.2 n) _ hfg
    obtain ⟨N,hN⟩ := eventually_atTop.mp (heC.and (hfg (hDn n)))
    exact ⟨g N,⟨N,rfl⟩,⟨(hN N le_rfl).1 rfl,(hN N le_rfl).2⟩⟩
  obtain ⟨g,hg,hmiss,hgE⟩ := residual_surviving_sequence B f hf ho hc hs y hbad E hE
  refine ⟨g,hg,hmiss,fun j n x hx => (hgE j n hx).1,?_⟩
  intro j n
  obtain ⟨x,hx⟩ := hs (g j)
  have hm : f x ∈ D n := (hgE j n hx).2
  rw [hx] at hm
  exact hDO n hm

omit [RegularSpace Y] [T2Space X] in
/-- From all contacts on one fiber, recover distinct witnesses along
every infinite binary branch. The disjoint CLOSED margins ensure that
branch distinction survives the limit. -/
theorem tree_contact_injection (f : X → Y) (hf : Continuous f)
    (z : Y) (O : ℕ → Set X) (path : (ℕ → Bool) → ℕ → ℕ)
    (hnest : ∀ b n, closure (O (path b (n+1))) ⊆ closure (O (path b n)))
    (hdis : ∀ b c, b ≠ c → ∃ n, Disjoint
      (closure (O (path b n))) (closure (O (path c n))))
    (hcontact : ∀ n, z ∈ f '' O n) :
    ∃ e : (ℕ → Bool) → X, Function.Injective e ∧ ∀ b, f (e b) = z := by
  classical
  have hex : ∀ b : ℕ → Bool, ∃ x, f x = z ∧ ∀ n, x ∈ closure (O (path b n)) := by
    intro b
    let D (n : ℕ) := f ⁻¹' {z} ∩ closure (O (path b n))
    have hD : ∀ n, IsClosed (D n) := fun n =>
      (isClosed_singleton.preimage hf).inter isClosed_closure
    have hne : ∀ n, (D n).Nonempty := by
      intro n
      obtain ⟨x,hx,hxz⟩ := hcontact (path b n)
      exact ⟨x,hxz,subset_closure hx⟩
    obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      D (fun n _ h => ⟨h.1,hnest b n h.2⟩) hne (hD 0).isCompact hD
    exact ⟨x,(mem_iInter.mp hx 0).1,fun n => (mem_iInter.mp hx n).2⟩
  choose e he using hex
  refine ⟨e,?_,fun b => (he b).1⟩
  intro b c heq
  apply Classical.byContradiction
  intro hne
  obtain ⟨n,hd⟩ := hdis b c hne
  exact (Set.disjoint_left.mp hd) ((he b).2 n) (heq.symm ▸ (he c).2 n)

/-- The survivor sequence retains every original closed test and every
binary branch, forcing each surviving fiber to have continuum-many
points. The binary-window construction in the manuscript provides the
hypotheses whenever the limiting fiber has a nonempty perfect subset. -/
theorem residual_tree_survivors (B : CountableWeakBase X)
    (f : X → Y) (hf : Continuous f) (ho : IsOpenMap f)
    (hc : IsClosedMap f) (hs : Function.Surjective f)
    (y : Y) (hbad : Failure f y)
    (C : ℕ → Set X) (hC : Admissible f y C)
    (O : ℕ → Set X) (hO : ∀ n, IsOpen (O n))
    (hcontact : ∀ n, y ∈ f '' O n)
    (path : (ℕ → Bool) → ℕ → ℕ)
    (hnest : ∀ b n, closure (O (path b (n+1))) ⊆ closure (O (path b n)))
    (hdis : ∀ b c, b ≠ c → ∃ n, Disjoint
      (closure (O (path b n))) (closure (O (path c n)))) :
    ∃ g : ℕ → Y, Tendsto g atTop (𝓝 y) ∧ (∀ j, g j ≠ y) ∧
      (∀ j n, g j ∈ FiberContained f (C n)) ∧
      ∀ j, ∃ e : (ℕ → Bool) → X, Function.Injective e ∧ ∀ b, f (e b) = g j := by
  obtain ⟨g,hg,hm,hgC,hgO⟩ := residual_all_contacts B f hf ho hc hs y hbad C hC O hO hcontact
  exact ⟨g,hg,hm,hgC,fun j => tree_contact_injection f hf (g j) O path hnest hdis (hgO j)⟩
end Tree

#print axioms pair_map_continuous
#print axioms pair_map_surjective
#print axioms pair_rectangle_image
#print axioms pair_map_open
#print axioms pair_domain_compact
#print axioms pair_map_closed
#print axioms joint_rank_stationary
#print axioms joint_rank_dominated
#print axioms pair_exclusion_open
#print axioms residual_all_contacts
#print axioms tree_contact_injection
#print axioms residual_tree_survivors
end PairContactRecovery
