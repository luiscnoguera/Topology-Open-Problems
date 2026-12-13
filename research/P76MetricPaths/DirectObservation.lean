import RelationalCertificates

open Set Topology TopologicalSpace FunctionCertificates

namespace P76DirectObservation
set_option autoImplicit false
set_option warningAsError true

-- Handwritten candidates. No compilation or axiom audit in this session.
variable {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]

def localFamily (H : Set (Set X)) (V : Set X) : Set (Set X) :=
  {O | IsOpen O ∧ V ∩ O ∈ H}

/-- Localize an arbitrary Scott test by a fixed open, not by a target preimage. -/
theorem localFamily_compact (H : Set (Set X)) (hH : CompactFamily H)
    (V : Set X) (hV : IsOpen V) : CompactFamily (localFamily H V) := by
  classical
  refine ⟨fun U hU => hU.1,?_,?_⟩
  · intro U hU O hO hsub
    exact ⟨hO,hH.2.1 _ hU.2 _ (hV.inter hO) (fun x hx => ⟨hx.1,hsub hx.2⟩)⟩
  · intro C hC hUC
    let D : Set (Set X) := (fun O : Set X => V ∩ O) '' C
    have hD : ∀ O ∈ D, IsOpen O := by
      rintro O ⟨P,hP,rfl⟩
      exact hV.inter (hC P hP)
    have he : ⋃₀ D = V ∩ ⋃₀ C := by
      ext x
      constructor
      · rintro ⟨O,⟨P,hP,rfl⟩,hx⟩
        exact ⟨hx.1,mem_sUnion.mpr ⟨P,hP,hx.2⟩⟩
      · intro hx
        obtain ⟨P,hP,hxP⟩ := mem_sUnion.mp hx.2
        exact mem_sUnion.mpr ⟨V ∩ P,⟨P,hP,rfl⟩,hx.1,hxP⟩
    obtain ⟨F,hF,hFH⟩ := hH.2.2 D hD (he.symm ▸ hUC.2)
    have hrep (O : F) : ∃ P ∈ C, V ∩ P = O.val := hF O.val O.property
    choose r hr hre using hrep
    let T : Finset (Set X) := F.attach.image r
    have hTC (P : Set X) (hP : P ∈ T) : P ∈ C := by
      obtain ⟨O,_,rfl⟩ := Finset.mem_image.mp hP
      exact hr O
    have hTo : IsOpen (⋃₀ (↑T : Set (Set X))) :=
      isOpen_sUnion (fun P hP => hC P (hTC P hP))
    refine ⟨T,hTC,hTo,?_⟩
    apply hH.2.1 _ hFH _ (hV.inter hTo)
    intro x hx
    obtain ⟨O,hO,hxO⟩ := mem_sUnion.mp hx
    let o : F := ⟨O,hO⟩
    have hxr : x ∈ V ∩ r o := by rw [hre o]; exact hxO
    exact ⟨hxr.1,mem_sUnion.mpr ⟨r o,
      Finset.mem_image.mpr ⟨o,Finset.mem_attach _ _,rfl⟩,hxr.2⟩⟩

/-- A single shared compact at a constant anchor controls the localized test,
even if U is not any continuous Z-valued preimage. -/
theorem constant_observation (H : Set (Set X)) (hH : CompactFamily H)
    (U : Set X) (hU : U ∈ H) (p : Z) (D : Set Z) (hD : IsOpen D)
    (hp : p ∈ D) (hZ : coTopology X Z = isTopology X Z) :
    ∃ A : Set X, IsCompact A ∧ ∀ g : X → Z, Continuous g →
      (∀ x ∈ A, g x = p) → U ∩ g ⁻¹' D ∈ H := by
  let f : X → Z := fun _ => p
  let M := localFamily H U
  have hM : CompactFamily M := localFamily_compact H hH U (hH.1 U hU)
  have he : f ⁻¹' D = (univ : Set X) := by ext x; simp [f,hp]
  have hmem : f ⁻¹' D ∈ M := by
    rw [he]
    refine ⟨isOpen_univ,?_⟩
    simpa using hU
  obtain ⟨F,hF,hall⟩ := compresses_iff_topologies.mpr hZ M hM D hD f
    continuous_const hmem
  obtain ⟨A,hA,_,hsub⟩ := clopen_merge (univ : Set X) isClosed_univ F
    (fun t ht => (hF t ht).1)
  refine ⟨A,hA,?_⟩
  intro g hg hga
  have htests : ∀ t ∈ F, MapsTo g t.1 t.2 := by
    intro t ht x hx
    have hxa : x ∈ A := hsub t ht ⟨hx,mem_univ x⟩
    rw [hga x hxa]
    exact (hF t ht).2.2 hx
  exact (hall g hg htests).2

theorem constant_clopen_test (H : Set (Set X)) (hH : CompactFamily H)
    (U : Set X) (hU : U ∈ H) (p r : Z) (D : Set Z)
    (hD : IsOpen D) (hp : p ∈ D) (hr : r ∉ D)
    (hZ : coTopology X Z = isTopology X Z) :
    ∃ A : Set X, IsCompact A ∧ ∀ C : Set X, IsOpen C → IsClosed C →
      A ⊆ C → U ∩ C ∈ H := by
  classical
  obtain ⟨A,hA,hobs⟩ := constant_observation H hH U hU p D hD hp hZ
  refine ⟨A,hA,?_⟩
  intro C hCo hCc hAC
  have hmem := hobs (FunctionCertificates.indicator p r C) (clopen_indicator_cont p r C hCo hCc)
    (fun x hx => by simp [FunctionCertificates.indicator,hAC hx])
  have he : FunctionCertificates.indicator p r C ⁻¹' D = C := by
    ext x
    by_cases hx : x ∈ C <;> simp [FunctionCertificates.indicator,hx,hp,hr]
  rwa [he] at hmem

def ConstantClopenTests (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ H : Set (Set X), CompactFamily H → ∀ U ∈ H,
    ∃ A : Set X, IsCompact A ∧ ∀ C : Set X, IsOpen C → IsClosed C →
      A ⊆ C → U ∩ C ∈ H

/-- Exact reduction for a fixed pair whose continuous preimages of opens are
clopen (in particular, a discrete target). -/
theorem clopen_tests_iff (p r : Z) (D : Set Z) (hD : IsOpen D)
    (hp : p ∈ D) (hr : r ∉ D)
    (hpre : ∀ f : X → Z, Continuous f → ∀ W : Set Z, IsOpen W →
      IsClosed (f ⁻¹' W)) :
    coTopology X Z = isTopology X Z ↔ ConstantClopenTests X := by
  constructor
  · intro h H hH U hU
    exact constant_clopen_test H hH U hU p r D hD hp hr h
  · intro h
    apply compresses_iff_topologies.mp
    classical
    intro H hH W hW f hf hmem
    let V := f ⁻¹' W
    have hVo : IsOpen V := hW.preimage hf
    have hVc : IsClosed V := hpre f hf W hW
    obtain ⟨A,hA,hobs⟩ := h H hH V hmem
    refine ⟨{(A ∩ V,W)},?_,?_⟩
    · intro t ht
      obtain rfl := Finset.mem_singleton.mp ht
      exact ⟨hA.inter_right hVc,hW,fun x hx => hx.2⟩
    · intro g hg htest
      let C : Set X := Vᶜ ∪ g ⁻¹' W
      have hCo : IsOpen C := hVc.isOpen_compl.union (hW.preimage hg)
      have hCc : IsClosed C := hVo.isClosed_compl.union (hpre g hg W hW)
      have hAC : A ⊆ C := by
        intro x hx
        by_cases hxV : x ∈ V
        · exact Or.inr (htest (A ∩ V,W) (Finset.mem_singleton_self _) ⟨hx,hxV⟩)
        · exact Or.inl hxV
      have hm := hobs C hCo hCc hAC
      apply hH.2.1 _ hm _ (hW.preimage hg)
      intro x hx
      rcases hx.2 with hbad | hgood
      · exact (hbad hx.1).elim
      · exact hgood

/-- Constructive equivalent of the clopen-topology no-escape condition
on the pair (V,U), independent of Scott families. -/
def CompactEscape (V U : Set X) : Prop :=
  ∀ A : Set X, IsCompact A → ∃ K : Set X, IsCompact K ∧ K ⊆ U ∧
    ∀ G : Set X, IsOpen G → K ⊆ G →
      ∃ C : Set X, IsOpen C ∧ IsClosed C ∧ A ⊆ C ∧ V ∩ C ⊆ G

def LocalCompactEscape (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ U : Set X, IsOpen U → ∀ x ∈ U,
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ CompactEscape V U

theorem escape_empty (U : Set X) : CompactEscape ∅ U := by
  intro A _
  refine ⟨∅,isCompact_empty,empty_subset _,?_⟩
  intro G _ _
  exact ⟨univ,isOpen_univ,isClosed_univ,subset_univ _,by simp⟩

/-- Crucially the compact observations A are shared, and the same C is
used for BOTH parts, obtained by intersection. -/
theorem escape_union {V R U : Set X}
    (hV : CompactEscape V U) (hR : CompactEscape R U) :
    CompactEscape (V ∪ R) U := by
  intro A hA
  obtain ⟨K,hK,hKU,hgenK⟩ := hV A hA
  obtain ⟨L,hL,hLU,hgenL⟩ := hR A hA
  refine ⟨K ∪ L,hK.union hL,union_subset hKU hLU,?_⟩
  intro G hG hKG
  obtain ⟨C,hCo,hCc,hAC,hVC⟩ := hgenK G hG (subset_union_left.trans hKG)
  obtain ⟨D,hDo,hDc,hAD,hRD⟩ := hgenL G hG (subset_union_right.trans hKG)
  refine ⟨C ∩ D,hCo.inter hDo,hCc.inter hDc,subset_inter hAC hAD,?_⟩
  intro x hx
  rcases hx.1 with h | h
  · exact hVC ⟨h,hx.2.1⟩
  · exact hRD ⟨h,hx.2.2⟩

theorem escape_finset (F : Finset (Set X)) (U : Set X)
    (hF : ∀ V ∈ F, CompactEscape V U) :
    CompactEscape (⋃₀ (↑F : Set (Set X))) U := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa using escape_empty U
  | @insert V F hVF ih =>
    rw [Finset.coe_insert,sUnion_insert]
    exact escape_union (hF V (Finset.mem_insert_self _ _))
      (ih (fun R hR => hF R (Finset.mem_insert_of_mem hR)))

theorem escape_compact_patch (V K U : Set X)
    (hK : IsCompact K) (hVK : V ⊆ K) (hKU : K ⊆ U) :
    CompactEscape V U := by
  intro A _
  refine ⟨K,hK,hKU,?_⟩
  intro G _ hKG
  exact ⟨univ,isOpen_univ,isClosed_univ,subset_univ _,fun x hx => hKG (hVK hx.1)⟩

/-- Direct ascent from the fixed target; no separation assumptions on X. -/
theorem constant_escape_consonant (hl : LocalCompactEscape X)
    (ht : ConstantClopenTests X) : Consonant X := by
  classical
  intro H hH U hU
  let S : Set (Set X) := {V | IsOpen V ∧ V ⊆ U ∧ CompactEscape V U}
  have he : ⋃₀ S = U := by
    ext x
    constructor
    · intro hx
      obtain ⟨V,hV,hxV⟩ := mem_sUnion.mp hx
      exact hV.2.1 hxV
    · intro hx
      obtain ⟨V,hV,hxV,hVU,hesc⟩ := hl U (hH.1 U hU) x hx
      exact mem_sUnion.mpr ⟨V,⟨hV,hVU,hesc⟩,hxV⟩
  obtain ⟨F,hFS,hFV⟩ := hH.2.2 S (fun V hV => hV.1) (he.symm ▸ hU)
  let V : Set X := ⋃₀ (↑F : Set (Set X))
  have hVesc : CompactEscape V U := escape_finset F U (fun R hR => (hFS R hR).2.2)
  obtain ⟨A,hA,hobs⟩ := ht H hH V hFV
  obtain ⟨K,hK,hKU,hgen⟩ := hVesc A hA
  refine ⟨K,hK,hKU,?_⟩
  intro G hG hKG
  obtain ⟨C,hCo,hCc,hAC,hsub⟩ := hgen G hG hKG
  exact hH.2.1 _ (hobs C hCo hCc hAC) G hG hsub

theorem direct_escape_detector (hl : LocalCompactEscape X)
    (p r : Z) (D : Set Z) (hD : IsOpen D) (hp : p ∈ D) (hr : r ∉ D) :
    coTopology X Z = isTopology X Z ↔ Consonant X := by
  constructor
  · intro hz
    exact constant_escape_consonant hl
      (fun H hH U hU => constant_clopen_test H hH U hU p r D hD hp hr hz)
  · exact consonance_all_targets

/-- The dual, Scott-closed family, expressed by the finite-union
formulation of directed inaccessibility. -/
def ScottBad (B : Set (Set X)) : Prop :=
  (∀ U ∈ B, IsOpen U) ∧
  (∀ U ∈ B, ∀ V, IsOpen V → V ⊆ U → V ∈ B) ∧
  ∀ C : Set (Set X), (∀ U ∈ C, IsOpen U) →
    (∀ F : Finset (Set X), (∀ U ∈ F, U ∈ C) → ⋃₀ (↑F : Set (Set X)) ∈ B) →
    ⋃₀ C ∈ B

def openComplement (B : Set (Set X)) : Set (Set X) :=
  {U | IsOpen U ∧ U ∉ B}

theorem compact_of_bad (B : Set (Set X)) (hB : ScottBad B) :
    CompactFamily (openComplement B) := by
  classical
  refine ⟨fun U hU => hU.1,?_,?_⟩
  · intro U hU V hV hUV
    exact ⟨hV,fun hv => hU.2 (hB.2.1 V hv U hU.1 hUV)⟩
  · intro C hC hUC
    by_contra hn
    apply hUC.2
    apply hB.2.2 C hC
    intro F hF
    by_contra hbad
    exact hn ⟨F,hF,isOpen_sUnion (fun U hU => hC U (hF U hU)),hbad⟩

theorem bad_of_compact (H : Set (Set X)) (hH : CompactFamily H) :
    ScottBad (openComplement H) := by
  classical
  refine ⟨fun U hU => hU.1,?_,?_⟩
  · intro U hU V hV hVU
    exact ⟨hV,fun hv => hU.2 (hH.2.1 V hv U hU.1 hVU)⟩
  · intro C hC hfin
    refine ⟨isOpen_sUnion hC,?_⟩
    intro hUC
    obtain ⟨F,hF,hFH⟩ := hH.2.2 C hC hUC
    exact (hfin F hF).2 hFH

/-- The localized observation rule R_Z; V,W,f remain fixed. -/
def ObservationClosed (B : Set (Set X)) (Z : Type*) [TopologicalSpace Z] : Prop :=
  ∀ V : Set X, IsOpen V → ∀ W : Set Z, IsOpen W →
    ∀ f : X → Z, Continuous f →
      (∀ F : Finset (Set X × Set Z),
        (∀ t ∈ F, IsCompact t.1 ∧ IsOpen t.2 ∧ MapsTo f t.1 t.2) →
        ∃ g : X → Z, Continuous g ∧ (∀ t ∈ F, MapsTo g t.1 t.2) ∧
          V ∩ g ⁻¹' W ∈ B) → V ∩ f ⁻¹' W ∈ B

/-- Exact Scott-closed-family version of D = E_Z. -/
theorem z_consonance_observation_closed :
    coTopology X Z = isTopology X Z ↔
      ∀ B : Set (Set X), ScottBad B → ObservationClosed B Z := by
  classical
  constructor
  · intro hz B hB V hV W hW f hf happ
    by_contra hbad
    let H := openComplement B
    have hH : CompactFamily H := compact_of_bad B hB
    let M := localFamily H V
    have hM : CompactFamily M := localFamily_compact H hH V hV
    have hm : f ⁻¹' W ∈ M := ⟨hW.preimage hf,hV.inter (hW.preimage hf),hbad⟩
    obtain ⟨F,hF,hall⟩ := compresses_iff_topologies.mpr hz M hM W hW f hf hm
    obtain ⟨g,hg,hgF,hgB⟩ := happ F hF
    exact (hall g hg hgF).2.2 hgB
  · intro hz
    apply compresses_iff_topologies.mp
    intro H hH W hW f hf hfH
    by_contra hn
    let B := openComplement H
    have hobs : ObservationClosed B Z := hz B (bad_of_compact H hH)
    have hbad : (univ : Set X) ∩ f ⁻¹' W ∈ B := by
      apply hobs univ isOpen_univ W hW f hf
      intro F hF
      by_cases hex : ∃ g : X → Z, Continuous g ∧ (∀ t ∈ F, MapsTo g t.1 t.2) ∧
          (univ : Set X) ∩ g ⁻¹' W ∈ B
      · exact hex
      · exfalso
        apply hn
        refine ⟨F,hF,?_⟩
        intro g hg hgF
        by_contra hng
        apply hex
        refine ⟨g,hg,hgF,isOpen_univ.inter (hW.preimage hg),?_⟩
        simpa using hng
    exact hbad.2 (by simpa using hfH)

def CompactAbsorbed (B : Set (Set X)) (U : Set X) : Prop :=
  ∀ K : Set X, IsCompact K → K ⊆ U → ∃ G ∈ B, K ⊆ G

/-- Exact Scott-closed-family version of D = K. -/
theorem consonance_absorbed :
    Consonant X ↔ ∀ B : Set (Set X), ScottBad B →
      ∀ U : Set X, IsOpen U → CompactAbsorbed B U → U ∈ B := by
  classical
  constructor
  · intro hc B hB U hU habs
    by_contra hbad
    let H := openComplement B
    have hH : CompactFamily H := compact_of_bad B hB
    obtain ⟨K,hK,hKU,hgen⟩ := hc H hH U ⟨hU,hbad⟩
    obtain ⟨G,hGB,hKG⟩ := habs K hK hKU
    exact (hgen G (hB.1 G hGB) hKG).2 hGB
  · intro hc H hH U hU
    by_contra hn
    let B := openComplement H
    have hB : ScottBad B := bad_of_compact H hH
    have habs : CompactAbsorbed B U := by
      intro K hK hKU
      by_cases hex : ∃ G ∈ B, K ⊆ G
      · exact hex
      · exfalso
        apply hn
        refine ⟨K,hK,hKU,?_⟩
        intro G hG hKG
        by_contra hng
        exact hex ⟨G,⟨hG,hng⟩,hKG⟩
    exact (hc B hB U (hH.1 U hU) habs).2 hU

/-- Exact conditional characterization of the original conclusion,
not a classification by simpler domain invariants. -/
theorem conditional_generation_iff (hz : coTopology X Z = isTopology X Z) :
    Consonant X ↔ ∀ B : Set (Set X), ScottBad B → ObservationClosed B Z →
      ∀ U : Set X, IsOpen U → CompactAbsorbed B U → U ∈ B := by
  constructor
  · intro h B hB _ U hU ha
    exact consonance_absorbed.mp h B hB U hU ha
  · intro h
    apply consonance_absorbed.mpr
    intro B hB U hU ha
    exact h B hB (z_consonance_observation_closed.mp hz B hB) U hU ha

#print axioms localFamily_compact
#print axioms constant_observation
#print axioms constant_clopen_test
#print axioms clopen_tests_iff
#print axioms escape_empty
#print axioms escape_union
#print axioms escape_finset
#print axioms escape_compact_patch
#print axioms constant_escape_consonant
#print axioms direct_escape_detector
#print axioms compact_of_bad
#print axioms bad_of_compact
#print axioms z_consonance_observation_closed
#print axioms consonance_absorbed
#print axioms conditional_generation_iff

end P76DirectObservation
