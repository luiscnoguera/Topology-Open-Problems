import RelationalCertificates

open Set Topology TopologicalSpace FunctionCertificates

namespace P76Components
set_option autoImplicit false
set_option warningAsError true

-- Candidate proof source. No new compilation has taken place.
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Pull a compact family through an open-set operation preserving unions. -/
def transport (T : Set X → Set Y) (H : Set (Set Y)) : Set (Set X) :=
  {U | IsOpen U ∧ T U ∈ H}

theorem transport_compact (T : Set X → Set Y)
    (hopen : ∀ U : Set X, IsOpen U → IsOpen (T U))
    (hmono : Monotone T)
    (hunion : ∀ C : Set (Set X), T (⋃₀ C) = ⋃₀ (T '' C))
    (H : Set (Set Y)) (hH : CompactFamily H) :
    CompactFamily (transport T H) := by
  classical
  refine ⟨fun U hU => hU.1,?_,?_⟩
  · intro U hU V hV hUV
    exact ⟨hV,hH.2.1 _ hU.2 _ (hopen _ hV) (hmono hUV)⟩
  · intro C hC hLC
    have hD : ∀ V ∈ T '' C, IsOpen V := by
      rintro V ⟨U,hU,rfl⟩
      exact hopen U (hC U hU)
    have hmem : ⋃₀ (T '' C) ∈ H := by
      rw [← hunion]
      exact hLC.2
    obtain ⟨F,hF,hFH⟩ := hH.2.2 (T '' C) hD hmem
    have hrep (V : F) : ∃ U ∈ C, T U = V.val := hF V.val V.property
    choose r hr hre using hrep
    let G : Finset (Set X) := F.attach.image r
    have hGC (U : Set X) (hU : U ∈ G) : U ∈ C := by
      obtain ⟨V,_,rfl⟩ := Finset.mem_image.mp hU
      exact hr V
    refine ⟨G,hGC,isOpen_sUnion (fun U hU => hC U (hGC U hU)),?_⟩
    rw [hunion]
    have hEq : T '' (↑G : Set (Set X)) = (↑F : Set (Set Y)) := by
      ext V
      constructor
      · rintro ⟨U,hU,rfl⟩
        obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hU
        rw [hre v]
        exact v.property
      · intro hV
        let v : F := ⟨V,hV⟩
        exact ⟨r v,Finset.mem_image.mpr ⟨v,Finset.mem_attach _ _,rfl⟩,hre v⟩
    rwa [hEq]

theorem preimage_family (s : Y → X) (hs : Continuous s)
    (H : Set (Set Y)) (hH : CompactFamily H) :
    CompactFamily (transport (fun U : Set X => s ⁻¹' U) H) := by
  apply transport_compact _ (fun U hU => hU.preimage hs)
    (fun _ _ h => preimage_mono h) _ H hH
  intro C
  ext y
  constructor
  · intro hy
    obtain ⟨U,hU,hsy⟩ := mem_sUnion.mp hy
    exact mem_sUnion.mpr ⟨s ⁻¹' U,⟨U,hU,rfl⟩,hsy⟩
  · rintro ⟨V,⟨U,hU,rfl⟩,hy⟩
    exact mem_sUnion.mpr ⟨U,hU,hy⟩

theorem image_family (s : X → Y) (hs : IsOpenMap s)
    (H : Set (Set Y)) (hH : CompactFamily H) :
    CompactFamily (transport (fun U : Set X => s '' U) H) := by
  apply transport_compact _ hs (fun _ _ h => image_mono h) _ H hH
  intro C
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨U,hU,hxU⟩ := mem_sUnion.mp hx
    exact mem_sUnion.mpr ⟨s '' U,⟨U,hU,rfl⟩,x,hxU,rfl⟩
  · rintro ⟨V,⟨U,hU,rfl⟩,x,hx,rfl⟩
    exact ⟨x,mem_sUnion.mpr ⟨U,hU,hx⟩,rfl⟩

/-- Compress an Isbell test using a lifted family on the domain of r.
This isolates the finite-observation transport common to retracts and perfect maps. -/
theorem compresses_descend (r : X → Y) (hr : Continuous r)
    (hX : Compresses X Z)
    (lift : Set (Set Y) → Set (Set X))
    (hL : ∀ H : Set (Set Y), CompactFamily H → CompactFamily (lift H))
    (he : ∀ (H : Set (Set Y)) (U : Set Y), IsOpen U →
      (r ⁻¹' U ∈ lift H ↔ U ∈ H)) : Compresses Y Z := by
  classical
  intro H hH W hW f hf hmem
  have hpre : (f ∘ r) ⁻¹' W ∈ lift H :=
    (he H _ (hW.preimage hf)).mpr hmem
  obtain ⟨F,hF,hall⟩ := hX (lift H) (hL H hH) W hW
    (f ∘ r) (hf.comp hr) hpre
  let push : Set X × Set Z → Set Y × Set Z := fun t => (r '' t.1,t.2)
  refine ⟨F.image push,?_,?_⟩
  · intro t ht
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hc,ho,hm⟩ := hF v hv
    exact ⟨hc.image hr,ho,by rintro y ⟨x,hx,rfl⟩; exact hm hx⟩
  · intro g hg htest
    apply (he H _ (hW.preimage hg)).mp
    exact hall (g ∘ r) (hg.comp hr) (fun t ht x hx =>
      htest (push t) (Finset.mem_image.mpr ⟨t,ht,rfl⟩) ⟨x,hx,rfl⟩)

theorem compresses_retract (r : X → Y) (s : Y → X)
    (hr : Continuous r) (hs : Continuous s) (hrs : Function.LeftInverse r s)
    (hX : Compresses X Z) : Compresses Y Z := by
  apply compresses_descend r hr hX (transport (fun U : Set X => s ⁻¹' U))
    (preimage_family s hs)
  intro H U hU
  change (IsOpen (r ⁻¹' U) ∧ s ⁻¹' (r ⁻¹' U) ∈ H) ↔ U ∈ H
  have he : s ⁻¹' (r ⁻¹' U) = U := by
    ext y
    change r (s y) ∈ U ↔ y ∈ U
    rw [hrs y]
  rw [he]
  exact and_iff_right (hU.preimage hr)

theorem z_consonant_retract (r : X → Y) (s : Y → X)
    (hr : Continuous r) (hs : Continuous s) (hrs : Function.LeftInverse r s)
    (hX : coTopology X Z = isTopology X Z) :
    coTopology Y Z = isTopology Y Z :=
  compresses_iff_topologies.mp (compresses_retract r s hr hs hrs
    (compresses_iff_topologies.mpr hX))

/-- A cover of a member of a compact family can be reduced to finite support. -/
theorem finite_support (C : Set (Set X)) (hC : ∀ A ∈ C, IsOpen A)
    (hcover : ⋃₀ C = (univ : Set X)) (H : Set (Set X))
    (hH : CompactFamily H) (U : Set X) (hU : U ∈ H) :
    ∃ F : Finset (Set X), (∀ A ∈ F, A ∈ C) ∧
      U ∩ ⋃₀ (↑F : Set (Set X)) ∈ H := by
  classical
  let D : Set (Set X) := (fun A : Set X => U ∩ A) '' C
  have hD : ∀ V ∈ D, IsOpen V := by
    rintro V ⟨A,hA,rfl⟩
    exact (hH.1 U hU).inter (hC A hA)
  have he : ⋃₀ D = U := by
    ext x
    constructor
    · rintro ⟨V,⟨A,_,rfl⟩,hx⟩
      exact hx.1
    · intro hx
      have hc : x ∈ ⋃₀ C := hcover.symm ▸ mem_univ x
      obtain ⟨A,hA,hxA⟩ := mem_sUnion.mp hc
      exact mem_sUnion.mpr ⟨U ∩ A,⟨A,hA,rfl⟩,hx,hxA⟩
  obtain ⟨G,hG,hGH⟩ := hH.2.2 D hD (he.symm ▸ hU)
  have hr (V : G) : ∃ A ∈ C, U ∩ A = V.val := hG V.val V.property
  choose r hrC hre using hr
  let F : Finset (Set X) := G.attach.image r
  have hFC (A : Set X) (hA : A ∈ F) : A ∈ C := by
    obtain ⟨V,_,rfl⟩ := Finset.mem_image.mp hA
    exact hrC V
  refine ⟨F,hFC,?_⟩
  apply hH.2.1 _ hGH _ ((hH.1 U hU).inter
    (isOpen_sUnion (fun A hA => hC A (hFC A hA))))
  intro x hx
  obtain ⟨V,hV,hxV⟩ := mem_sUnion.mp hx
  let v : G := ⟨V,hV⟩
  have h : x ∈ U ∩ r v := by rw [hre v]; exact hxV
  exact ⟨h.1,mem_sUnion.mpr ⟨r v,
      Finset.mem_image.mpr ⟨v,Finset.mem_attach _ _,rfl⟩,h.2⟩⟩

/-- An open embedded subspace can handle a test whose restriction already
belongs to the ambient compact family. -/
theorem compresses_local (j : Y → X) (hj : Continuous j) (ho : IsOpenMap j)
    (hY : Compresses Y Z) (H : Set (Set X)) (hH : CompactFamily H)
    (W : Set Z) (hW : IsOpen W) (f : X → Z) (hf : Continuous f)
    (hmem : j '' ((f ∘ j) ⁻¹' W) ∈ H) :
    ∃ F : Finset (Set X × Set Z),
      (∀ t ∈ F, IsCompact t.1 ∧ IsOpen t.2 ∧ MapsTo f t.1 t.2) ∧
      ∀ g : X → Z, Continuous g → (∀ t ∈ F, MapsTo g t.1 t.2) → g ⁻¹' W ∈ H := by
  classical
  let L := transport (fun U : Set Y => j '' U) H
  have hL : CompactFamily L := image_family j ho H hH
  obtain ⟨F,hF,hall⟩ := hY L hL W hW (f ∘ j) (hf.comp hj)
    ⟨hW.preimage (hf.comp hj),hmem⟩
  let push : Set Y × Set Z → Set X × Set Z := fun t => (j '' t.1,t.2)
  refine ⟨F.image push,?_,?_⟩
  · intro t ht
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hc,hw,hm⟩ := hF v hv
    exact ⟨hc.image hj,hw,by rintro x ⟨y,hy,rfl⟩; exact hm hy⟩
  · intro g hg htest
    have hpass := hall (g ∘ j) (hg.comp hj) (fun t ht y hy =>
      htest (push t) (Finset.mem_image.mpr ⟨t,ht,rfl⟩) ⟨y,hy,rfl⟩)
    exact hH.2.1 _ hpass.2 _ (hW.preimage hg) (by
      rintro x ⟨y,hy,rfl⟩
      exact hy)

/-- Finite unions of clopen pieces, rather than their individual tests, suffice. -/
theorem compresses_of_finite_pieces (C : Set (Set X))
    (hC : ∀ A ∈ C, IsOpen A ∧ IsClosed A)
    (hcover : ⋃₀ C = (univ : Set X))
    (hpieces : ∀ F : Finset (Set X), (∀ A ∈ F, A ∈ C) →
      Compresses (⋃₀ (↑F : Set (Set X)) : Set X) Z) :
    Compresses X Z := by
  intro H hH W hW f hf hmem
  obtain ⟨F,hFC,hF⟩ := finite_support C (fun A hA => (hC A hA).1)
    hcover H hH _ hmem
  let S : Set X := ⋃₀ (↑F : Set (Set X))
  have hS : IsOpen S := (finite_clopen_union F (fun A hA => hC A (hFC A hA))).1
  let j : S → X := Subtype.val
  have hj : Continuous j := continuous_subtype_val
  have ho : IsOpenMap j := by
    intro V hV
    obtain ⟨O,hO,he⟩ := isOpen_induced_iff.mp hV
    have he' : j '' V = O ∩ S := by
      ext x
      constructor
      · rintro ⟨y,hy,rfl⟩
        exact ⟨by rw [← he] at hy; exact hy,y.property⟩
      · intro hx
        let y : S := ⟨x,hx.2⟩
        exact ⟨y,by rw [← he]; exact hx.1,rfl⟩
    rw [he']
    exact hO.inter hS
  have he : j '' ((f ∘ j) ⁻¹' W) = f ⁻¹' W ∩ S := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨hy,y.property⟩
    · intro hx
      exact ⟨⟨x,hx.2⟩,hx.1,rfl⟩
  apply compresses_local j hj ho (hpieces F hFC) H hH W hW f hf
  rw [he]
  exact hF

/-- Upper observation on the range: the entire fibre lies in U. -/
def upper (q : X → Y) (U : Set X) : Set Y :=
  {y | q ⁻¹' ({y} : Set Y) ⊆ U}

theorem upper_eq (q : X → Y) (U : Set X) :
    upper q U = (q '' Uᶜ)ᶜ := by
  classical
  ext y
  constructor
  · intro hy hbad
    obtain ⟨x,hx,hxy⟩ := hbad
    exact hx (hy hxy)
  · intro hy x hx
    by_contra hbad
    exact hy ⟨x,hbad,hx⟩

theorem upper_open (q : X → Y) (hc : IsClosedMap q)
    (U : Set X) (hU : IsOpen U) : IsOpen (upper q U) := by
  rw [upper_eq]
  exact (hc _ hU.isClosed_compl).isOpen_compl

theorem upper_mono (q : X → Y) : Monotone (upper q) :=
  fun _ _ h _ hy => hy.trans h

theorem upper_preimage (q : X → Y) (hs : Function.Surjective q)
    (V : Set Y) : upper q (q ⁻¹' V) = V := by
  ext y
  constructor
  · intro hy
    obtain ⟨x,rfl⟩ := hs y
    exact hy (mem_singleton (q x))
  · intro hy x hx
    exact (mem_singleton_iff.mp hx).symm ▸ hy

theorem upper_finite (q : X → Y)
    (hf : ∀ y : Y, IsCompact (q ⁻¹' ({y} : Set Y)))
    (C : Set (Set X)) (hC : ∀ U ∈ C, IsOpen U)
    {y : Y} (hy : y ∈ upper q (⋃₀ C)) :
    ∃ F : Finset (Set X), (∀ U ∈ F, U ∈ C) ∧
      y ∈ upper q (⋃₀ (↑F : Set (Set X))) := by
  classical
  have hcov : q ⁻¹' ({y} : Set Y) ⊆ ⋃ U : C, U.val := by
    intro x hx
    obtain ⟨U,hU,hxU⟩ := mem_sUnion.mp (hy hx)
    exact mem_iUnion.mpr ⟨⟨U,hU⟩,hxU⟩
  obtain ⟨F,hF⟩ := (hf y).elim_finite_subcover (fun U : C => U.val)
    (fun U => hC U.val U.property) hcov
  refine ⟨F.image Subtype.val,?_,?_⟩
  · intro U hU
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hU
    exact v.property
  · intro x hx
    obtain ⟨U,hUF,hxU⟩ := mem_iUnion₂.mp (hF hx)
    exact mem_sUnion.mpr ⟨U.val,Finset.mem_image.mpr ⟨U,hUF,rfl⟩,hxU⟩

/-- Compact fibres provide finite support for the upper observation.
No assertion of preservation of binary unions is needed. -/
theorem upper_family (q : X → Y) (hc : IsClosedMap q)
    (hf : ∀ y : Y, IsCompact (q ⁻¹' ({y} : Set Y)))
    (H : Set (Set Y)) (hH : CompactFamily H) :
    CompactFamily (transport (upper q) H) := by
  classical
  refine ⟨fun U hU => hU.1,?_,?_⟩
  · intro U hU V hV hUV
    exact ⟨hV,hH.2.1 _ hU.2 _ (upper_open q hc V hV) (upper_mono q hUV)⟩
  · intro C hC hLC
    let D : Set (Set Y) := {V | ∃ F : Finset (Set X),
      (∀ U ∈ F, U ∈ C) ∧ upper q (⋃₀ (↑F : Set (Set X))) = V}
    have hD : ∀ V ∈ D, IsOpen V := by
      rintro V ⟨F,hF,rfl⟩
      exact upper_open q hc _ (isOpen_sUnion (fun U hU => hC U (hF U hU)))
    have he : ⋃₀ D = upper q (⋃₀ C) := by
      ext y
      constructor
      · rintro ⟨V,⟨F,hF,rfl⟩,hy⟩
        apply upper_mono q _ hy
        intro x hx
        obtain ⟨U,hU,hxU⟩ := mem_sUnion.mp hx
        exact mem_sUnion.mpr ⟨U,hF U hU,hxU⟩
      · intro hy
        obtain ⟨F,hF,hyF⟩ := upper_finite q hf C hC hy
        exact mem_sUnion.mpr ⟨_,⟨F,hF,rfl⟩,hyF⟩
    obtain ⟨G,hG,hGH⟩ := hH.2.2 D hD (he.symm ▸ hLC.2)
    have hrep (V : G) : ∃ F : Finset (Set X), (∀ U ∈ F, U ∈ C) ∧
        upper q (⋃₀ (↑F : Set (Set X))) = V.val := hG V.val V.property
    choose r hrC hre using hrep
    let T : Finset (Set X) := G.attach.biUnion r
    have hTC (U : Set X) (hU : U ∈ T) : U ∈ C := by
      obtain ⟨V,_,hUV⟩ := Finset.mem_biUnion.mp hU
      exact hrC V U hUV
    have hTo : IsOpen (⋃₀ (↑T : Set (Set X))) :=
      isOpen_sUnion (fun U hU => hC U (hTC U hU))
    refine ⟨T,hTC,hTo,?_⟩
    apply hH.2.1 _ hGH _ (upper_open q hc _ hTo)
    intro y hy
    obtain ⟨V,hV,hyV⟩ := mem_sUnion.mp hy
    let v : G := ⟨V,hV⟩
    have hy' : y ∈ upper q (⋃₀ (↑(r v) : Set (Set X))) := by
      rw [hre v]
      exact hyV
    apply upper_mono q _ hy'
    intro x hx
    obtain ⟨U,hU,hxU⟩ := mem_sUnion.mp hx
    exact mem_sUnion.mpr ⟨U,Finset.mem_biUnion.mpr ⟨v,Finset.mem_attach _ _,hU⟩,hxU⟩

theorem z_consonant_perfect_descends (q : X → Y) (hq : Continuous q)
    (hc : IsClosedMap q) (hs : Function.Surjective q)
    (hf : ∀ y : Y, IsCompact (q ⁻¹' ({y} : Set Y)))
    (hX : coTopology X Z = isTopology X Z) :
    coTopology Y Z = isTopology Y Z := by
  apply compresses_iff_topologies.mp
  apply compresses_descend q hq (compresses_iff_topologies.mpr hX)
    (transport (upper q)) (upper_family q hc hf)
  intro H U hU
  change (IsOpen (q ⁻¹' U) ∧ upper q (q ⁻¹' U) ∈ H) ↔ U ∈ H
  rw [upper_preimage q hs]
  exact and_iff_right (hU.preimage hq)

/-- The old clopen-domain theorem is used on the quotient, not on X. -/
theorem consonant_clopen_range (q : X → Y) (hq : Continuous q)
    (hc : IsClosedMap q) (hs : Function.Surjective q)
    (hf : ∀ y : Y, IsCompact (q ⁻¹' ({y} : Set Y)))
    (hb : ClopenBasis Y) (p r : Z) (W : Set Z)
    (hW : IsOpen W) (hp : p ∈ W) (hr : r ∉ W)
    (hX : coTopology X Z = isTopology X Z) : Consonant Y :=
  (clopen_domain_detector hb p r W hW hp hr).mp
    (z_consonant_perfect_descends q hq hc hs hf hX)

#print axioms transport_compact
#print axioms preimage_family
#print axioms image_family
#print axioms compresses_descend
#print axioms compresses_retract
#print axioms z_consonant_retract
#print axioms finite_support
#print axioms compresses_local
#print axioms compresses_of_finite_pieces
#print axioms upper_eq
#print axioms upper_open
#print axioms upper_mono
#print axioms upper_preimage
#print axioms upper_finite
#print axioms upper_family
#print axioms z_consonant_perfect_descends
#print axioms consonant_clopen_range

end P76Components
