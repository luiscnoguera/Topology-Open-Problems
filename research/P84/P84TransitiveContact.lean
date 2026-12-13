import P84CompactCapture

open Set Filter Topology
open P84CompactCapture

namespace P84TransitiveContact

variable {X Y : Type*} [MetricSpace X] [TopologicalSpace Y]

def Fiber (f : X → Y) (y : Y) : Set X := f ⁻¹' {y}

def Foreign (f : X → Y) (y : Y) : Set (X × X) :=
  {p | f p.1 = f p.2 ∧ f p.1 ≠ y}

def Joint (f : X → Y) (y : Y) (a b : X) : Prop :=
  (a, b) ∈ closure (Foreign f y)

def OnFiber (f : X → Y) (y : Y) (a b : X) : Prop :=
  a ∈ Fiber f y ∧ b ∈ Fiber f y ∧ (a = b ∨ Joint f y a b)

omit [TopologicalSpace Y] in
theorem joint_symm {f : X → Y} {y : Y} {a b : X}
    (h : Joint f y a b) : Joint f y b a := by
  have hswap : Prod.swap '' Foreign f y ⊆ Foreign f y := by
    rintro p ⟨q, ⟨he, hn⟩, rfl⟩
    exact ⟨he.symm, fun hh => hn (he.trans hh)⟩
  exact closure_mono hswap
    (image_closure_subset_closure_image continuous_swap ⟨(a,b), h, rfl⟩)

theorem contact_subsequence {f : X → Y} (hc : Continuous f) (hf : IsClosedMap f)
    {y : Y} {u v : ℕ → X} {a : X}
    (ha : f a = y) (hu : Tendsto u atTop (𝓝 a))
    (hr : ∀ n, Joint f y (u n) (v n)) :
    ∃ (b : X) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (v ∘ φ) atTop (𝓝 b) ∧
      f b = y ∧ Joint f y a b := by
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hε : ∀ n, 0 < ε n := fun n => by dsimp [ε]; positivity
  have htε : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have happ : ∀ n, ∃ p ∈ Foreign f y, dist (u n, v n) p < ε n :=
    fun n => Metric.mem_closure_iff.mp (hr n) (ε n) (hε n)
  choose p hp hd using happ
  have hfst : Tendsto (fun n => (p n).1) atTop (𝓝 a) := by
    apply hu.congr_dist
    apply squeeze_zero (fun _ => dist_nonneg) _ htε
    intro n
    exact (le_max_left _ _).trans (hd n).le
  have hfun : (f ∘ fun n => (p n).2) = (f ∘ fun n => (p n).1) :=
    funext fun n => (hp n).1.symm
  have hl : Tendsto (f ∘ fun n => (p n).2) atTop (𝓝 y) := by
    rw [hfun, ← ha]
    exact (hc.tendsto a).comp hfst
  obtain ⟨b, φ, hby, hφ, hlim⟩ :=
    label_limit_subsequence hf hl (fun n h => (hp n).2 ((hp n).1.trans h))
  have htt : Tendsto φ atTop atTop := hφ.tendsto_atTop
  have hv : Tendsto (v ∘ φ) atTop (𝓝 b) := by
    apply hlim.congr_dist
    apply squeeze_zero (fun _ => dist_nonneg) _ (htε.comp htt)
    intro n
    rw [Function.comp_apply, Function.comp_apply, dist_comm]
    exact (le_max_right _ _).trans (hd (φ n)).le
  have hpair : Tendsto (p ∘ φ) atTop (𝓝 (a,b)) :=
    (hfst.comp htt).prodMk_nhds hlim
  exact ⟨b, φ, hφ, hv, hby, mem_closure_of_tendsto hpair
    (Eventually.of_forall fun n => hp (φ n))⟩

theorem contact_class_compact {f : X → Y} (hc : Continuous f) (hf : IsClosedMap f)
    {a : X} :
    IsCompact {b | OnFiber f (f a) a b} := by
  apply UniformSpace.isCompact_iff_isSeqCompact.mpr
  intro u hu
  by_cases h : ∃ᶠ n in atTop, u n = a
  · obtain ⟨φ, hφ, he⟩ := extraction_of_frequently_atTop h
    exact ⟨a, ⟨rfl, rfl, Or.inl rfl⟩, φ, hφ, by
      rw [show u ∘ φ = fun _ : ℕ => a from funext he]
      exact tendsto_const_nhds⟩
  · have hh : ∀ᶠ n in atTop, u n ≠ a := not_frequently.mp h
    obtain ⟨N, hN⟩ := eventually_atTop.mp hh
    let ψ (n : ℕ) := N + n
    have hψ : StrictMono ψ := fun _ _ hlt => Nat.add_lt_add_left hlt _
    have hj : ∀ n, Joint f (f a) a ((u ∘ ψ) n) := fun n =>
      ((hu (ψ n)).2.2).resolve_left (Ne.symm (hN _ (Nat.le_add_right _ _)))
    obtain ⟨b, φ, hφ, hlim, hby, hr⟩ :=
      contact_subsequence hc hf rfl (tendsto_const_nhds (x := a)) hj
    exact ⟨b, ⟨rfl, hby, Or.inr hr⟩, ψ ∘ φ, hψ.comp hφ, hlim⟩


def Rel (f : X → Y) (a b : X) : Prop :=
  f a = f b ∧ (IsCompact (Fiber f (f a)) ∨ a = b ∨ Joint f (f a) a b)

def TransitiveContact (f : X → Y) : Prop :=
  ∀ y, ¬ IsCompact (Fiber f y) → Transitive (OnFiber f y)

def contactSetoid (f : X → Y) (ht : TransitiveContact f) : Setoid X where
  r := Rel f
  iseqv := {
    refl := fun _ => ⟨rfl, Or.inr (Or.inl rfl)⟩
    symm := by
      intro a b h
      refine ⟨h.1.symm, ?_⟩
      rw [← h.1]
      rcases h.2 with hk | he | hj
      · exact Or.inl hk
      · exact Or.inr (Or.inl he.symm)
      · exact Or.inr (Or.inr (joint_symm hj))
    trans := by
      intro a b c hab hbc
      refine ⟨hab.1.trans hbc.1, ?_⟩
      by_cases hk : IsCompact (Fiber f (f a))
      · exact Or.inl hk
      · have h1 : OnFiber f (f a) a b := ⟨rfl, hab.1.symm, hab.2.resolve_left hk⟩
        have h2 : OnFiber f (f a) b c := by
          refine ⟨hab.1.symm, (hab.1.trans hbc.1).symm, ?_⟩
          rw [hab.1] at hk ⊢
          exact hbc.2.resolve_left hk
        exact Or.inr <| (ht _ hk h1 h2).2.2
  }

theorem rel_class_compact {f : X → Y} (hc : Continuous f) (hf : IsClosedMap f) (a : X) :
    IsCompact {b | Rel f a b} := by
  by_cases hk : IsCompact (Fiber f (f a))
  · convert hk using 1
    ext b
    change (f a = f b ∧ (IsCompact (Fiber f (f a)) ∨ a = b ∨ Joint f (f a) a b)) ↔
      f b = f a
    simp [hk, eq_comm]
  · convert contact_class_compact hc hf (a := a) using 1
    ext b
    change (f a = f b ∧ (IsCompact (Fiber f (f a)) ∨ a = b ∨ Joint f (f a) a b)) ↔
      (f a = f a ∧ f b = f a ∧ (a = b ∨ Joint f (f a) a b))
    simp [hk, eq_comm]

theorem closed_rel_saturation {f : X → Y} (hc : Continuous f) (hf : IsClosedMap f)
    {A : Set X} (hA : IsClosed A) : IsClosed {a | ∃ b ∈ A, Rel f a b} := by
  apply IsSeqClosed.isClosed
  intro u a hu hlim
  choose v hv hrel using hu
  by_cases hforeign : ∃ᶠ n in atTop, f (u n) ≠ f a
  · obtain ⟨ψ, hψ, hneq⟩ := extraction_of_frequently_atTop hforeign
    have huψ := hlim.comp hψ.tendsto_atTop
    have hfv : Tendsto (f ∘ (v ∘ ψ)) atTop (𝓝 (f a)) := by
      rw [show f ∘ (v ∘ ψ) = f ∘ (u ∘ ψ) from funext fun i =>
        (hrel (ψ i)).1.symm]
      exact (hc.tendsto a).comp huψ
    obtain ⟨b, φ, hb, hφ, hvlim⟩ := label_limit_subsequence hf hfv
      (fun n h => hneq n ((hrel (ψ n)).1.trans h))
    have hp := (huψ.comp hφ.tendsto_atTop).prodMk_nhds hvlim
    have hJ : Joint f (f a) a b := mem_closure_of_tendsto hp
      (Eventually.of_forall fun n => ⟨(hrel (ψ (φ n))).1, hneq (φ n)⟩)
    exact ⟨b, hA.mem_of_tendsto hvlim (Eventually.of_forall fun n => hv (ψ (φ n))),
      hb.symm, Or.inr (Or.inr hJ)⟩
  · have hsame : ∀ᶠ n in atTop, f (u n) = f a := by simpa using not_frequently.mp hforeign
    by_cases hk : IsCompact (Fiber f (f a))
    · obtain ⟨n, hn⟩ := hsame.exists
      exact ⟨v n, hv n, hn.symm.trans (hrel n).1, Or.inl hk⟩
    · by_cases he : ∃ᶠ n in atTop, u n = v n
      · obtain ⟨φ, hφ, hEq⟩ := extraction_of_frequently_atTop he
        have haA := hA.mem_of_tendsto (hlim.comp hφ.tendsto_atTop)
          (Eventually.of_forall fun n => by
            change u (φ n) ∈ A
            rw [hEq n]
            exact hv (φ n))
        exact ⟨a, haA, rfl, Or.inr (Or.inl rfl)⟩
      · obtain ⟨N, hN⟩ := eventually_atTop.mp (hsame.and (not_frequently.mp he))
        let ψ (n : ℕ) : ℕ := N + n
        have hψ : StrictMono ψ := fun _ _ h => Nat.add_lt_add_left h _
        have hJ : ∀ n, Joint f (f a) ((u ∘ ψ) n) ((v ∘ ψ) n) := by
          intro n
          have h := hN (ψ n) (Nat.le_add_right N n)
          have hr := (hrel (ψ n)).2
          rw [h.1] at hr
          exact (hr.resolve_left hk).resolve_left h.2
        obtain ⟨b, φ, _, hvlim, hb, hj⟩ :=
          contact_subsequence hc hf rfl (hlim.comp hψ.tendsto_atTop) hJ
        exact ⟨b, hA.mem_of_tendsto hvlim (Eventually.of_forall fun n => hv (ψ (φ n))),
          hb.symm, Or.inr (Or.inr hj)⟩

noncomputable def collapse (f : X → Y) (ht : TransitiveContact f) :
    X → Quotient (contactSetoid f ht) := @Quotient.mk' X (contactSetoid f ht)

noncomputable def induced (f : X → Y) (ht : TransitiveContact f) :
    Quotient (contactSetoid f ht) → Y :=
  Quotient.lift f (fun _ _ h => h.1)

omit [TopologicalSpace Y] in
theorem collapse_eq_iff {f : X → Y} {ht : TransitiveContact f} {a b : X} :
    collapse f ht a = collapse f ht b ↔ Rel f a b :=
  by
  change @Quotient.mk X (contactSetoid f ht) a = @Quotient.mk X (contactSetoid f ht) b ↔
    (contactSetoid f ht).r a b
  exact ⟨Quotient.exact, Quotient.sound⟩

theorem collapse_isClosedMap {f : X → Y} (hc : Continuous f) (hf : IsClosedMap f)
    (ht : TransitiveContact f) : IsClosedMap (collapse f ht) := by
  intro A hA
  change IsClosed ((@Quotient.mk' X (contactSetoid f ht)) '' A)
  apply isQuotientMap_quotient_mk'.isClosed_preimage.mp
  convert closed_rel_saturation hc hf hA using 1
  ext a
  change (∃ b ∈ A, collapse f ht b = collapse f ht a) ↔ ∃ b ∈ A, Rel f a b
  exact ⟨fun ⟨b, hb, he⟩ => ⟨b, hb, collapse_eq_iff.mp he.symm⟩,
    fun ⟨b, hb, he⟩ => ⟨b, hb, (collapse_eq_iff.mpr he).symm⟩⟩

theorem collapse_compact_fibers {f : X → Y} (hc : Continuous f) (hf : IsClosedMap f)
    (ht : TransitiveContact f) (z : Quotient (contactSetoid f ht)) :
    IsCompact (collapse f ht ⁻¹' {z}) := by
  refine Quotient.inductionOn z ?_
  intro a
  convert rel_class_compact hc hf a using 1
  ext b
  change collapse f ht b = collapse f ht a ↔ Rel f a b
  exact eq_comm.trans collapse_eq_iff

theorem P84_under_transitive_contact {f : X → Y} (hc : Continuous f) (hf : IsClosedMap f)
    (hs : Function.Surjective f) (ht : TransitiveContact f)
    (hcount : ∀ y, ¬ IsCompact (Fiber f y) → (Fiber f y).Countable) :
    (Continuous (collapse f ht) ∧ IsClosedMap (collapse f ht) ∧
      ∀ z, IsCompact (collapse f ht ⁻¹' {z})) ∧
    (Continuous (induced f ht) ∧ IsClosedMap (induced f ht) ∧
      Function.Surjective (induced f ht) ∧ ∀ y, (Fiber (induced f ht) y).Countable) := by
  have hq : IsQuotientMap (collapse f ht) :=
    @isQuotientMap_quotient_mk' X _ (contactSetoid f ht)
  have hcomp : induced f ht ∘ collapse f ht = f := rfl
  refine ⟨⟨hq.continuous, collapse_isClosedMap hc hf ht, collapse_compact_fibers hc hf ht⟩,
    hq.continuous_iff.mpr (hcomp.symm ▸ hc), ?_, ?_, ?_⟩
  · intro A hA
    convert hf (collapse f ht ⁻¹' A) (hA.preimage hq.continuous) using 1
    ext y
    constructor
    · rintro ⟨z, hz, he⟩
      obtain ⟨x, rfl⟩ := hq.surjective z
      exact ⟨x, hz, he⟩
    · rintro ⟨x, hx, he⟩
      exact ⟨collapse f ht x, hx, he⟩
  · intro y
    obtain ⟨x, rfl⟩ := hs y
    exact ⟨collapse f ht x, rfl⟩
  · intro y
    have hE : Fiber (induced f ht) y = collapse f ht '' Fiber f y := by
      ext z
      constructor
      · intro hz
        obtain ⟨x, rfl⟩ := hq.surjective z
        exact ⟨x, hz, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact hx
    rw [hE]
    by_cases hk : IsCompact (Fiber f y)
    · obtain ⟨a, ha⟩ := hs y
      apply (countable_singleton (collapse f ht a)).mono
      rintro _ ⟨b, hb, rfl⟩
      change collapse f ht b = collapse f ht a
      have hb' : f b = y := hb
      exact collapse_eq_iff.mpr ⟨hb'.trans ha.symm, Or.inl (hb'.symm ▸ hk)⟩
    · exact (hcount y hk).image _

theorem hausdorff_of_closed_compact_fibers {Z : Type*} [TopologicalSpace Z]
    {q : X → Z} (hs : Function.Surjective q) (hq : IsClosedMap q)
    (hK : ∀ z, IsCompact (q ⁻¹' {z})) : T2Space Z := by
  constructor
  intro z w hzw
  have hd : Disjoint (q ⁻¹' {z}) (q ⁻¹' {w}) := by
    rw [Set.disjoint_left]
    intro x hx hw
    exact hzw ((show q x = z from hx).symm.trans (show q x = w from hw))
  obtain ⟨U, V, hU, hV, hZU, hWV, hUV⟩ :=
    SeparatedNhds.of_isCompact_isCompact_isClosed (hK z) (hK w) (hK w).isClosed hd
  refine ⟨(q '' Uᶜ)ᶜ, (q '' Vᶜ)ᶜ,
    (hq _ hU.isClosed_compl).isOpen_compl, (hq _ hV.isClosed_compl).isOpen_compl,
    ?_, ?_, ?_⟩
  · rintro ⟨x, hx, he⟩
    exact hx (hZU he)
  · rintro ⟨x, hx, he⟩
    exact hx (hWV he)
  · rw [Set.disjoint_left]
    intro e heU heV
    obtain ⟨x, rfl⟩ := hs e
    have xu : x ∈ U := by by_contra h; exact heU ⟨x, h, rfl⟩
    have xv : x ∈ V := by by_contra h; exact heV ⟨x, h, rfl⟩
    exact Set.disjoint_left.mp hUV xu xv

theorem P84_hausdorff_perfect_factor {f : X → Y} (hc : Continuous f)
    (hf : IsClosedMap f) (hs : Function.Surjective f) (ht : TransitiveContact f)
    (hcount : ∀ y, ¬ IsCompact (Fiber f y) → (Fiber f y).Countable) :
    T2Space (Quotient (contactSetoid f ht)) ∧ IsProperMap (collapse f ht) ∧
      Continuous (induced f ht) ∧ IsClosedMap (induced f ht) ∧
      Function.Surjective (induced f ht) ∧ ∀ y, (Fiber (induced f ht) y).Countable := by
  obtain ⟨⟨hqc, hqcl, hK⟩, hg⟩ := P84_under_transitive_contact hc hf hs ht hcount
  have hq : IsQuotientMap (collapse f ht) :=
    @isQuotientMap_quotient_mk' X _ (contactSetoid f ht)
  exact ⟨hausdorff_of_closed_compact_fibers hq.surjective hqcl hK,
    isProperMap_iff_isClosedMap_and_compact_fibers.mpr ⟨hqc, hqcl, hK⟩, hg⟩

theorem transitive_contact_of_finitely_many_large_fibers [T1Space Y]
    {f : X → Y} (hc : Continuous f)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ B : Set Y, B.Finite ∧
      ∀ a b, f a = f b → f a ∉ B → dist a b < ε) :
    TransitiveContact f := by
  have hjoint : ∀ {y a b}, f a = y → Joint f y a b → a = b := by
    intro y a b ha hj
    by_contra hne
    let ε := dist a b / 2
    have hε : 0 < ε := half_pos (dist_pos.mpr hne)
    obtain ⟨B, hfin, hB⟩ := hsmall ε hε
    let C : Set (X × X) := (fun p : X × X => f p.1) ⁻¹' (B \ {y})
    let D : Set (X × X) := {p | dist p.1 p.2 ≤ ε}
    have hC : IsClosed C := (hfin.diff (t := {y})).isClosed.preimage (hc.comp continuous_fst)
    have hD : IsClosed D :=
      isClosed_le (continuous_fst.dist continuous_snd) continuous_const
    have hFD : Foreign f y ⊆ C ∪ D := by
      rintro p ⟨he, hn⟩
      by_cases hm : f p.1 ∈ B
      · exact Or.inl ⟨hm, hn⟩
      · exact Or.inr (hB _ _ he hm).le
    have hd : dist a b ≤ ε :=
      (closure_minimal hFD (hC.union hD) hj).resolve_left (fun h => h.2 ha)
    exact (not_le_of_gt hε) (by dsimp [ε] at *; linarith)
  intro y _ a b c hab hbc
  have hab' : a = b := hab.2.2.elim id (hjoint hab.1)
  have hbc' : b = c := hbc.2.2.elim id (hjoint hbc.1)
  exact ⟨hab.1, hbc.2.1, Or.inl (hab'.trans hbc')⟩

def SafeOpen {Z : Type*} (q : X → Z) (U : Set X) : Set Z := (q '' Uᶜ)ᶜ

omit [MetricSpace X] in
theorem safeOpen_iff {Z : Type*} {q : X → Z} {U : Set X} {z : Z} :
    z ∈ SafeOpen q U ↔ q ⁻¹' {z} ⊆ U := by
  constructor
  · intro hz x hx
    by_contra hn
    exact hz ⟨x, hn, hx⟩
  · intro h
    rintro ⟨x, hx, he⟩
    exact hx (h he)

theorem normal_of_closed_surjection {Z : Type*} [TopologicalSpace Z] {q : X → Z}
    (hc : Continuous q) (hf : IsClosedMap q) (hs : Function.Surjective q) : NormalSpace Z := by
  constructor
  intro A B hA hB hd
  obtain ⟨U, V, hU, hV, hAU, hBV, hUV⟩ :=
    normal_separation (hA.preimage hc) (hB.preimage hc) (hd.preimage q)
  refine ⟨SafeOpen q U, SafeOpen q V, (hf _ hU.isClosed_compl).isOpen_compl,
    (hf _ hV.isClosed_compl).isOpen_compl, ?_, ?_, ?_⟩
  · intro a ha
    apply safeOpen_iff.mpr
    intro x hx
    exact hAU (by simpa only [mem_preimage, (show q x = a from hx)] using ha)
  · intro b hb
    apply safeOpen_iff.mpr
    intro x hx
    exact hBV (by simpa only [mem_preimage, (show q x = b from hx)] using hb)
  · rw [Set.disjoint_left]
    intro z hzU hzV
    obtain ⟨x, rfl⟩ := hs z
    exact Set.disjoint_left.mp hUV (safeOpen_iff.mp hzU rfl) (safeOpen_iff.mp hzV rfl)

theorem secondCountable_of_closed_compact_fibers [SecondCountableTopology X]
    {Z : Type*} [TopologicalSpace Z] {q : X → Z} (hc : Continuous q) (hf : IsClosedMap q)
    (hs : Function.Surjective q) (hK : ∀ z, IsCompact (q ⁻¹' {z})) :
    SecondCountableTopology Z := by
  obtain ⟨B, hBn, _, hB⟩ := TopologicalSpace.exists_countable_basis X
  let S : Set (Set (Set X)) := {s | s.Finite ∧ s ⊆ B}
  let G : Set (Set Z) := (fun s : Set (Set X) => SafeOpen q (⋃₀ s)) '' S
  have hGn : G.Countable := (countable_setOf_finite_subset hBn).image _
  have hGb : TopologicalSpace.IsTopologicalBasis G := by
    apply TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
    · rintro _ ⟨s, hsB, rfl⟩
      exact (hf _ (isOpen_sUnion (fun V hV => hB.isOpen (hsB.2 hV))).isClosed_compl).isOpen_compl
    · intro z V hz hv
      let T : Set (Set X) := {U | U ∈ B ∧ U ⊆ q ⁻¹' V}
      have hcover : q ⁻¹' {z} ⊆ ⋃₀ T := by
        intro x hx
        have hxV : x ∈ q ⁻¹' V := by change q x ∈ V; rwa [show q x = z from hx]
        obtain ⟨U, hUB, hxU, hUV⟩ :=
          hB.mem_nhds_iff.mp ((hv.preimage hc).mem_nhds hxV)
        exact mem_sUnion_of_mem hxU ⟨hUB, hUV⟩
      rw [sUnion_eq_biUnion] at hcover
      obtain ⟨s, hsT, hsfin, hsK⟩ :=
        (hK z).elim_finite_subcover_image (fun U hU => hB.isOpen hU.1) hcover
      rw [← sUnion_eq_biUnion] at hsK
      refine ⟨SafeOpen q (⋃₀ s), ⟨s, ⟨hsfin, fun U hU => (hsT hU).1⟩, rfl⟩,
        safeOpen_iff.mpr hsK, ?_⟩
      intro w hw
      obtain ⟨x, rfl⟩ := hs w
      obtain ⟨U, hUs, hxU⟩ := mem_sUnion.mp (safeOpen_iff.mp hw (show q x = q x from rfl))
      exact (hsT hUs).2 hxU
  exact hGb.secondCountableTopology hGn

theorem P84_metrizable_factor_of_secondCountable [SecondCountableTopology X]
    {f : X → Y} (hc : Continuous f) (hf : IsClosedMap f)
    (hs : Function.Surjective f) (ht : TransitiveContact f)
    (hcount : ∀ y, ¬ IsCompact (Fiber f y) → (Fiber f y).Countable) :
    TopologicalSpace.MetrizableSpace (Quotient (contactSetoid f ht)) ∧
      Continuous (induced f ht) ∧ IsClosedMap (induced f ht) ∧
      Function.Surjective (induced f ht) ∧ ∀ y, (Fiber (induced f ht) y).Countable := by
  obtain ⟨hT2, hproper, hg⟩ := P84_hausdorff_perfect_factor hc hf hs ht hcount
  letI := hT2
  obtain ⟨hqc, hqcl, hK⟩ := isProperMap_iff_isClosedMap_and_compact_fibers.mp hproper
  have hq : IsQuotientMap (collapse f ht) :=
    @isQuotientMap_quotient_mk' X _ (contactSetoid f ht)
  letI := normal_of_closed_surjection hqc hqcl hq.surjective
  letI := secondCountable_of_closed_compact_fibers hqc hqcl hq.surjective hK
  exact ⟨inferInstance, hg⟩

#print axioms joint_symm
#print axioms contact_subsequence
#print axioms contact_class_compact
#print axioms closed_rel_saturation
#print axioms P84_under_transitive_contact
#print axioms P84_hausdorff_perfect_factor
#print axioms transitive_contact_of_finitely_many_large_fibers
#print axioms P84_metrizable_factor_of_secondCountable
end P84TransitiveContact
