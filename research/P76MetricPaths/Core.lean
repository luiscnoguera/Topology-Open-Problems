import RelationalCertificates

open Set Topology TopologicalSpace FunctionCertificates FunctionCertificates.Concordance

namespace MetricPathDetectors
set_option autoImplicit false
set_option warningAsError true

-- Candidate source: not compiled in the authoring environment.
universe u v
variable {X Z : Type u} [TopologicalSpace X] [TopologicalSpace Z]

def DetectingPath (Z : Type u) [TopologicalSpace Z] : Prop :=
  ∃ g : ℝ → Z, Continuous g ∧ ∃ W : Set Z, IsOpen W ∧ g 1 ∈ W ∧ g 0 ∉ W

def RealChain (b : X) : Prop :=
  ∀ x : X, ∃ (p q : ℝ → X), Continuous p ∧ Continuous q ∧
    p 0 = b ∧ p 1 = q 0 ∧ q 1 = x

theorem endpoint_membership (h : ¬ DetectingPath Z) (g : ℝ → Z)
    (hg : Continuous g) (W : Set Z) (hW : IsOpen W) :
    g 1 ∈ W ↔ g 0 ∈ W := by
  constructor
  · intro h1
    by_contra h0
    exact h ⟨g,hg,W,hW,h1,h0⟩
  · intro h0
    by_contra h1
    let g' : ℝ → Z := fun t => g (1-t)
    have hg' : Continuous g' := hg.comp (continuous_const.sub continuous_id)
    apply h
    refine ⟨g',hg',W,hW,?_,?_⟩
    · simpa [g'] using h0
    · simpa [g'] using h1

theorem chain_membership (b : X) (hb : RealChain b)
    (hn : ¬ DetectingPath Z) (f : C(X,Z)) (W : Set Z) (hW : IsOpen W)
    (x : X) : f x ∈ W ↔ f b ∈ W := by
  obtain ⟨p,q,hp,hq,h0,hm,h1⟩ := hb x
  have hP := endpoint_membership hn (f ∘ p) (f.continuous.comp hp) W hW
  have hQ := endpoint_membership hn (f ∘ q) (f.continuous.comp hq) W hW
  change f (p 1) ∈ W ↔ f (p 0) ∈ W at hP
  change f (q 1) ∈ W ↔ f (q 0) ∈ W at hQ
  rw [h0,hm] at hP
  rw [h1] at hQ
  exact hQ.trans hP

-- P74's evaluation argument, with the generic point replaced by real chains.
theorem chain_harmonic (b : X) (hb : RealChain b) (hn : ¬ DetectingPath Z) :
    coTopology X Z = isTopology X Z ∧ Concordant X Z := by
  have he : @Continuous (C(X,Z) × X) Z
      (@instTopologicalSpaceProd _ _ (coTopology X Z) inferInstance)
      inferInstance (fun z => z.1 z.2) := by
    letI : TopologicalSpace C(X,Z) := coTopology X Z
    apply continuous_def.mpr
    intro W hW
    have eq : (fun z : C(X,Z) × X => z.1 z.2) ⁻¹' W =
        coTest {b} W ×ˢ (univ : Set X) := by
      ext z
      change z.1 z.2 ∈ W ↔ z.1 ∈ coTest {b} W ∧ z.2 ∈ (univ : Set X)
      simp only [mem_univ, and_true]
      constructor
      · intro hz x hx
        simpa only [mem_singleton_iff.mp hx] using
          (chain_membership b hb hn z.1 W hW z.2).mp hz
      · intro hz
        exact (chain_membership b hb hn z.1 W hW z.2).mpr (hz (mem_singleton b))
    rw [eq]
    have hopen : IsOpen (coTest {b} W) :=
      isOpen_generateFrom_of_mem ⟨{b}, W, isCompact_singleton, hW, rfl⟩
    exact hopen.prod isOpen_univ
  have h1 : splitTopology X Z ≤ isTopology X Z := split_finest _ isbell_splitting
  have h2 : isTopology X Z ≤ coTopology X Z := is_finer_co
  have h3 : coTopology X Z ≤ splitTopology X Z := split_le_conjoining _ he
  exact ⟨le_antisymm (h3.trans h1) h2, le_antisymm (h2.trans h3) h1⟩

theorem detecting_sufficient [CompletelyRegularSpace X] (h : DetectingPath Z) :
    coTopology X Z = isTopology X Z ↔ Consonant X := by
  obtain ⟨g,hg,W,hW,h1,h0⟩ := h
  exact path_domain_detector g hg W hW h1 h0

-- General domain retraction transfer (different from target retraction).
theorem consonant_domain_retract {A : Type u} {B : Type v}
    [TopologicalSpace A] [TopologicalSpace B]
    (s : B → A) (r : A → B) (hs : Continuous s) (hr : Continuous r)
    (hrs : Function.LeftInverse r s) (hA : Consonant A) : Consonant B := by
  classical
  intro H hH U hU
  let L : Set (Set A) := {V | IsOpen V ∧ s ⁻¹' V ∈ H}
  have hL : CompactFamily L := by
    refine ⟨fun V h => h.1,?_,?_⟩
    · intro V hV W hW hVW
      exact ⟨hW,hH.2.1 _ hV.2 _ (hW.preimage hs) (preimage_mono hVW)⟩
    · intro C hC hLC
      let D : Set (Set B) := (fun V : Set A => s ⁻¹' V) '' C
      have hD : ∀ W ∈ D, IsOpen W := by
        rintro W ⟨V,hV,rfl⟩
        exact (hC V hV).preimage hs
      have he : ⋃₀ D = s ⁻¹' ⋃₀ C := by
        ext x
        constructor
        · rintro ⟨W,⟨V,hV,rfl⟩,hx⟩
          exact mem_sUnion.mpr ⟨V,hV,hx⟩
        · intro hx
          obtain ⟨V,hV,hxV⟩ := mem_sUnion.mp hx
          exact mem_sUnion.mpr ⟨s ⁻¹' V,⟨V,hV,rfl⟩,hxV⟩
      obtain ⟨F,hF,hFH⟩ := hH.2.2 D hD (he ▸ hLC.2)
      have hrep (W : F) : ∃ V ∈ C, s ⁻¹' V = W.val := hF W.val W.property
      choose v hvC hve using hrep
      let T : Finset (Set A) := F.attach.image v
      refine ⟨T,?_,?_,?_⟩
      · intro V hV
        obtain ⟨W,_,rfl⟩ := Finset.mem_image.mp hV
        exact hvC W
      · apply isOpen_sUnion
        intro V hV
        obtain ⟨W,_,rfl⟩ := Finset.mem_image.mp hV
        exact hC _ (hvC W)
      · have he' : s ⁻¹' ⋃₀ (↑T : Set (Set A)) = ⋃₀ (↑F : Set (Set B)) := by
          ext x
          constructor
          · intro hx
            obtain ⟨V,hV,hxV⟩ := mem_sUnion.mp hx
            obtain ⟨W,_,rfl⟩ := Finset.mem_image.mp hV
            exact mem_sUnion.mpr ⟨W.val,W.property,by rwa [← hve W]⟩
          · intro hx
            obtain ⟨W,hW,hxW⟩ := mem_sUnion.mp hx
            let w : F := ⟨W,hW⟩
            exact mem_sUnion.mpr ⟨v w,Finset.mem_image.mpr ⟨w,Finset.mem_attach _ _,rfl⟩,
              by change x ∈ s ⁻¹' v w; rw [hve w]; exact hxW⟩
        rw [he']
        exact hFH
  have hpre (V : Set B) : s ⁻¹' (r ⁻¹' V) = V := by
    ext x
    change r (s x) ∈ V ↔ x ∈ V
    rw [hrs x]
  have hU' : r ⁻¹' U ∈ L := ⟨(hH.1 U hU).preimage hr,by rw [hpre]; exact hU⟩
  obtain ⟨K,hK,hKU,hgen⟩ := hA L hL _ hU'
  refine ⟨r '' K,hK.image hr,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact hKU hx
  · intro V hV hKV
    have hsub : K ⊆ r ⁻¹' V := fun x hx => hKV ⟨x,hx,rfl⟩
    have hmem := (hgen _ (hV.preimage hr) hsub).2
    rwa [hpre] at hmem

-- Explicit plane witness, parametrized by a subspace of the real line.
abbrev Spine (B : Set ℝ) := {p : ℝ × ℝ // p.1 ∈ B ∨ p.2 = 0}
def base (B : Set ℝ) : Spine B := ⟨(0,0),Or.inr rfl⟩

theorem spine_chain (B : Set ℝ) : RealChain (base B) := by
  intro x
  let p : ℝ → Spine B := fun t => ⟨(t*x.val.1,0),Or.inr rfl⟩
  let q : ℝ → Spine B := fun t =>
    ⟨(x.val.1,t*x.val.2),x.property.elim Or.inl (fun h => Or.inr (by simp [h]))⟩
  have hp : Continuous p := by
    apply Continuous.subtype_mk
    exact (continuous_id.mul continuous_const).prodMk continuous_const
  have hq : Continuous q := by
    apply Continuous.subtype_mk
    exact continuous_const.prodMk (continuous_id.mul continuous_const)
  refine ⟨p,q,hp,hq,?_,?_,?_⟩ <;> apply Subtype.ext <;> simp [p,q,base]

def Positive (B : Set ℝ) : Set (Spine B) := {x | 0 < x.val.2}

theorem positive_open (B : Set ℝ) : IsOpen (Positive B) :=
  isOpen_lt continuous_const (continuous_snd.comp continuous_subtype_val)

theorem spine_dissonant (B : Set ℝ) (hB : ¬ Consonant B) : ¬ Consonant (Spine B) := by
  intro hX
  have hj : IsOpenEmbedding (Subtype.val : Positive B → Spine B) := by
    first
    | exact (positive_open B).isOpenEmbedding_subtypeVal
    | exact ⟨isEmbedding_subtype_val,by simpa using positive_open B⟩
  have hA := consonant_open_embedding Subtype.val hj hX
  let s : B → Positive B := fun b => ⟨⟨(b.val,1),Or.inl b.property⟩,by
    change (0:ℝ)<1
    norm_num⟩
  let r : Positive B → B := fun x => ⟨x.val.val.1,by
    rcases x.val.property with h | h
    · exact h
    · have hx := x.property
      change 0 < x.val.val.2 at hx
      rw [h] at hx
      exact (lt_irrefl _ hx).elim⟩
  have hs : Continuous s := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact continuous_subtype_val.prodMk continuous_const
  have hr : Continuous r := by
    apply Continuous.subtype_mk
    exact continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)
  exact hB (consonant_domain_retract s r hs hr (fun _ => rfl) hA)

-- This concrete input is the published Costantini–Watson theorem, not an axiom
-- added to the Lean environment. It remains a hypothesis of the formal result.
def rationalLine : Set ℝ := range (fun q : ℚ => (q : ℝ))

theorem universal_metric (hQ : ¬ Consonant rationalLine)
    (Z : Type) [TopologicalSpace Z] :
    ((∀ (Y : Type) [MetricSpace Y], coTopology Y Z = isTopology Y Z → Consonant Y)
      ↔ DetectingPath Z) ∧
    ((∀ (Y : Type) [MetricSpace Y],
        (coTopology Y Z = isTopology Y Z ∧ Concordant Y Z) → Consonant Y)
      ↔ DetectingPath Z) := by
  have nec (h : ∀ (Y : Type) [MetricSpace Y],
      (coTopology Y Z = isTopology Y Z ∧ Concordant Y Z) → Consonant Y) :
      DetectingPath Z := by
    by_contra hn
    exact spine_dissonant rationalLine hQ (h (Spine rationalLine)
      (chain_harmonic (base rationalLine) (spine_chain rationalLine) hn))
  exact ⟨⟨fun h => nec (fun Y _ hh => h Y hh.1),
      fun h Y _ hh => (detecting_sufficient h).mp hh⟩,
    ⟨nec,fun h Y _ hh => (detecting_sufficient h).mp hh.1⟩⟩

theorem individual_chain [CompletelyRegularSpace X] (b : X) (hb : RealChain b) :
    ((coTopology X Z = isTopology X Z → Consonant X) ↔
      Consonant X ∨ DetectingPath Z) ∧
    (((coTopology X Z = isTopology X Z ∧ Concordant X Z) → Consonant X) ↔
      Consonant X ∨ DetectingPath Z) := by
  have nec (h : (coTopology X Z = isTopology X Z ∧ Concordant X Z) → Consonant X) :
      Consonant X ∨ DetectingPath Z := by
    by_cases hz : DetectingPath Z
    · exact Or.inr hz
    · exact Or.inl (h (chain_harmonic b hb hz))
  have suff (h : Consonant X ∨ DetectingPath Z)
      (he : coTopology X Z = isTopology X Z) : Consonant X := by
    rcases h with hx | hz
    · exact hx
    · exact (detecting_sufficient hz).mp he
  exact ⟨⟨fun h => nec (fun hh => h hh.1),suff⟩,
    ⟨nec,fun h hh => suff h hh.1⟩⟩

#print axioms individual_chain
#print axioms endpoint_membership
#print axioms chain_membership
#print axioms chain_harmonic
#print axioms detecting_sufficient
#print axioms consonant_domain_retract
#print axioms spine_chain
#print axioms positive_open
#print axioms spine_dissonant
#print axioms universal_metric

end MetricPathDetectors
