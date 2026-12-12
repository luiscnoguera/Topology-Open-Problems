import VietorisFiberRecovery

namespace CompactWeakProducts
open Set Filter Topology WeakBaseTransfer VietorisFiberRecovery
universe u v
variable {X : Type u} [TopologicalSpace X] [T2Space X] [CompactSpace X]
variable {Z : Type v} [TopologicalSpace Z] [T2Space Z] [CompactSpace Z]

omit [T2Space X] [CompactSpace X] in
theorem weak_sequential (B : CountableWeakBase X) : SequentialSpace X := by
  constructor
  intro A hA
  by_contra hc
  obtain ⟨x,hx,g,hg,hl⟩ := IsolatedLiftRecovery.nonclosed_sequence B A hc
  exact hx (hA hg hl)

omit [CompactSpace X] [T2Space X] [T2Space Z] [CompactSpace Z] in
/-- Projection of a sequentially closed relation over a closed window
is closed, using sequential compactness of the actual second factor. -/
theorem seqclosed_window_projection [SequentialSpace X] [SeqCompactSpace Z]
    (A : Set (X × Z)) (hA : IsSeqClosed A) (K : Set Z) (hK : IsClosed K) :
    IsClosed (Prod.fst '' (A ∩ (univ ×ˢ K))) := by
  apply IsSeqClosed.isClosed
  intro g x hg hl
  classical
  have he : ∀ n, ∃ z ∈ K, (g n,z) ∈ A := by
    intro n
    obtain ⟨p,hp,hp1⟩ := hg n
    exact ⟨p.2,hp.2.2,by rw [← hp1]; exact hp.1⟩
  choose b hb hAb using he
  obtain ⟨z,m,hm,hmz⟩ := SeqCompactSpace.tendsto_subseq b
  have hz : z ∈ K := hK.mem_of_tendsto hmz (Eventually.of_forall fun n => hb (m n))
  have hp : Tendsto (fun n => (g (m n),b (m n))) atTop (𝓝 (x,z)) :=
    (hl.comp hm.tendsto_atTop).prodMk_nhds hmz
  exact ⟨(x,z),⟨hA (fun n => hAb (m n)) hp,mem_univ x,hz⟩,rfl⟩

omit [CompactSpace X] [T2Space X] [CompactSpace Z] [T2Space Z] in
/-- Compact WFC factors have sequential product. Do not assume that
sequentiality is inherited by arbitrary products. -/
theorem sequential_product_of_seqcompact [SequentialSpace X]
    [SequentialSpace Z] [SeqCompactSpace Z] [RegularSpace Z] :
    SequentialSpace (X × Z) := by
  constructor
  intro A hA
  apply isOpen_compl_iff.mp
  rw [isOpen_prod_iff]
  intro x z hz
  let S : Set Z := {b | (x,b) ∈ A}
  have hS : IsClosed S := by
    apply IsSeqClosed.isClosed
    intro g b hg hl
    exact hA hg (tendsto_const_nhds.prodMk_nhds hl)
  obtain ⟨K,hKn,hKc,hKS⟩ := exists_mem_nhds_isClosed_subset
    (hS.isOpen_compl.mem_nhds (show z ∈ Sᶜ from hz))
  let P := Prod.fst '' (A ∩ (univ ×ˢ K))
  have hP : IsClosed P := seqclosed_window_projection A hA K hKc
  have hx : x ∈ Pᶜ := by
    rintro ⟨p,hp,hpx⟩
    have hs : p.2 ∈ S := by
      change (x,p.2) ∈ A
      rw [← hpx]
      exact hp.1
    exact (hKS hp.2.2) hs
  refine ⟨Pᶜ,interior K,hP.isOpen_compl,isOpen_interior,hx,
    mem_interior_iff_mem_nhds.mpr hKn,?_⟩
  intro p hp hbad
  exact hp.1 ⟨p,⟨hbad,mem_univ _,interior_subset hp.2⟩,rfl⟩

omit [CompactSpace X] in
/-- The product rectangles are a genuine countable weak base, not merely
a pointwise network. -/
def compact_product_weak_base (B : CountableWeakBase X) (D : CountableWeakBase Z) :
    CountableWeakBase (X × Z) where
  sets p n := B.sets p.1 n ×ˢ D.sets p.2 n
  center p n := ⟨B.center p.1 n,D.center p.2 n⟩
  mono p n m hnm := fun _ h => ⟨B.mono p.1 hnm h.1,D.mono p.2 hnm h.2⟩
  open_iff U := by
    letI : SequentialSpace X := weak_sequential B
    letI : SequentialSpace Z := weak_sequential D
    letI : SeqCompactSpace Z := weak_compact_seqcompact D
    letI : SequentialSpace (X × Z) := sequential_product_of_seqcompact
    constructor
    · intro hU p hp
      obtain ⟨V,W,hV,hW,hpV,hpW,hsub⟩ := (isOpen_prod_iff.mp hU) p.1 p.2 hp
      obtain ⟨n,hn⟩ := (B.open_iff V).mp hV p.1 hpV
      obtain ⟨m,hm⟩ := (D.open_iff W).mp hW p.2 hpW
      exact ⟨max n m,fun q hq => hsub ⟨hn (B.mono p.1 (le_max_left _ _) hq.1),
        hm (D.mono p.2 (le_max_right _ _) hq.2)⟩⟩
    · intro hU
      rw [← isClosed_compl_iff]
      apply IsSeqClosed.isClosed
      intro g p hg hl hp
      obtain ⟨n,hn⟩ := hU p hp
      have h1 := weakset_sequential B.toWeakBase p.1 _ ⟨n,rfl⟩ _
        (continuous_fst.continuousAt.tendsto.comp hl)
      have h2 := weakset_sequential D.toWeakBase p.2 _ ⟨n,rfl⟩ _
        (continuous_snd.continuousAt.tendsto.comp hl)
      obtain ⟨N,hN⟩ := eventually_atTop.mp (h1.and h2)
      exact hg N (hn (hN N le_rfl))

omit [CompactSpace X] in
/-- Closed heredity for the actual weak-base definition. -/
def closed_subtype_weak_base (B : CountableWeakBase X) (S : Set X) (hS : IsClosed S) :
    CountableWeakBase S where
  sets p n := Subtype.val ⁻¹' B.sets p.val n
  center p n := B.center p.val n
  mono p n m hnm := preimage_mono (B.mono p.val hnm)
  open_iff U := by
    constructor
    · intro hU p hp
      obtain ⟨V,hV,he⟩ := isOpen_induced_iff.mp hU
      have hpV : p.val ∈ V := by
        change p ∈ Subtype.val ⁻¹' V
        rw [he]
        exact hp
      obtain ⟨n,hn⟩ := (B.open_iff V).mp hV p.val hpV
      refine ⟨n,?_⟩
      intro q hq
      have hqV : q.val ∈ V := hn hq
      change q ∈ U
      rw [← he]
      exact hqV
    · intro hU
      let A : Set X := Subtype.val '' (Uᶜ)
      have hA : IsClosed A := by
        apply Classical.byContradiction
        intro hc
        obtain ⟨x,hx,g,hg,hl⟩ := IsolatedLiftRecovery.nonclosed_sequence B A hc
        have hxS : x ∈ S := hS.mem_of_tendsto hl
          (Eventually.of_forall fun n => by
            obtain ⟨p,_,hp⟩ := hg n
            exact hp ▸ p.property)
        let p : S := ⟨x,hxS⟩
        have hp : p ∈ U := by
          apply Classical.byContradiction
          intro hn
          exact hx ⟨p,hn,rfl⟩
        obtain ⟨n,hn⟩ := hU p hp
        obtain ⟨N,hN⟩ := eventually_atTop.mp
          (weakset_sequential B.toWeakBase x _ ⟨n,rfl⟩ g hl)
        obtain ⟨q,hq,hgq⟩ := hg N
        apply hq
        apply hn
        change q.val ∈ B.sets x n
        rw [hgq]
        exact hN N le_rfl
      have he : U = Subtype.val ⁻¹' Aᶜ := by
        ext p
        constructor
        · intro hp
          rintro ⟨q,hq,hqp⟩
          exact hq (Subtype.ext hqp ▸ hp)
        · intro hp
          apply Classical.byContradiction
          intro hn
          exact hp ⟨p,hn,rfl⟩
      rw [he]
      exact hA.isOpen_compl.preimage continuous_subtype_val

omit [CompactSpace X] in
/-- In particular the SAME fiber product has a genuine weak base. -/
def compact_fiber_product_weak_base (B : CountableWeakBase X) (D : CountableWeakBase Z)
    (Y : Type*) [TopologicalSpace Y] [T2Space Y]
    (f : X → Y) (g : Z → Y) (hf : Continuous f) (hg : Continuous g) :
    CountableWeakBase {p : X × Z | f p.1 = g p.2} :=
  closed_subtype_weak_base (compact_product_weak_base B D) _
    (isClosed_eq (hf.comp continuous_fst) (hg.comp continuous_snd))

#print axioms weak_sequential
#print axioms seqclosed_window_projection
#print axioms sequential_product_of_seqcompact
#print axioms compact_product_weak_base
#print axioms closed_subtype_weak_base
#print axioms compact_fiber_product_weak_base
end CompactWeakProducts
