import P84TransitiveContact

open Set Filter Topology
open P84CompactCapture P84TransitiveContact

namespace P84FiberCode

universe u v

variable {X : Type u} {Y : Type v} [MetricSpace X] [TopologicalSpace Y]
variable {Z : Type u} [MetricSpace Z]

/-- A continuous code that is closed on each original fiber, with compact
joint cells and countable range on each fiber. -/
structure FiberCode (f : X → Y) (h : X → Z) : Prop where
  continuous_code : Continuous h
  closed_slice : ∀ y (A : Set X), IsClosed A →
    IsClosed (h '' (A ∩ Fiber f y))
  compact_cell : ∀ x, IsCompact {b | f b = f x ∧ h b = h x}
  countable_slice : ∀ y, (h '' Fiber f y).Countable

/-- Exact unresolved existence target of the code approach (not asserted). -/
def MixedCodeExistence (f : X → Y) : Prop :=
  ∃ (W : Type u) (m : MetricSpace W), letI := m
    ∃ h : X → W, FiberCode f h

/-- Closedness bridge: same-label recovery uses the closed slice of the
code; foreign-label recovery uses the original closed map. -/
theorem closed_code_saturation {f : X → Y} {h : X → Z}
    (hc : Continuous f) (hf : IsClosedMap f) (hh : Continuous h)
    (hSlice : ∀ y (A : Set X), IsClosed A →
      IsClosed (h '' (A ∩ Fiber f y)))
    {A : Set X} (hA : IsClosed A) :
    IsClosed {a | ∃ b ∈ A, f b = f a ∧ h b = h a} := by
  apply IsSeqClosed.isClosed
  intro u a hu hlim
  choose v hv he using hu
  by_cases hforeign : ∃ᶠ n in atTop, f (u n) ≠ f a
  · obtain ⟨ψ, hψ, hneq⟩ := extraction_of_frequently_atTop hforeign
    have huψ := hlim.comp hψ.tendsto_atTop
    have hfv : Tendsto (f ∘ (v ∘ ψ)) atTop (𝓝 (f a)) := by
      rw [show f ∘ (v ∘ ψ) = f ∘ (u ∘ ψ) from
        funext fun n => (he (ψ n)).1]
      exact (hc.tendsto a).comp huψ
    obtain ⟨b, φ, hb, hφ, hvlim⟩ := label_limit_subsequence hf hfv
      (fun n hn => hneq n ((he (ψ n)).1.symm.trans hn))
    have h1 : Tendsto (fun n => h (v (ψ (φ n)))) atTop (𝓝 (h b)) :=
      (hh.tendsto b).comp hvlim
    have h2 : Tendsto (fun n => h (v (ψ (φ n)))) atTop (𝓝 (h a)) := by
      rw [show (fun n => h (v (ψ (φ n)))) = (fun n => h (u (ψ (φ n)))) from
        funext fun n => (he (ψ (φ n))).2]
      exact (hh.tendsto a).comp (huψ.comp hφ.tendsto_atTop)
    exact ⟨b, hA.mem_of_tendsto hvlim
      (Eventually.of_forall fun n => hv (ψ (φ n))), hb,
      tendsto_nhds_unique h1 h2⟩
  · have hs : ∀ᶠ n in atTop, f (u n) = f a := by
      simpa using not_frequently.mp hforeign
    have ht : Tendsto (h ∘ u) atTop (𝓝 (h a)) :=
      (hh.tendsto a).comp hlim
    have hm : ∀ᶠ n in atTop, (h ∘ u) n ∈ h '' (A ∩ Fiber f (f a)) :=
      hs.mono fun n hn => ⟨v n, ⟨hv n, (he n).1.trans hn⟩, (he n).2⟩
    obtain ⟨b, hb, hhb⟩ := (hSlice (f a) A hA).mem_of_tendsto ht hm
    exact ⟨b, hb.1, hb.2, hhb⟩

#print axioms closed_code_saturation


/-- The missing universal assertion for the mixed normal form. -/
def MixedCodeConjecture [T2Space Y] (f : X → Y) : Prop :=
  (Continuous f ∧ IsClosedMap f ∧ Function.Surjective f ∧
    ∀ y, ¬ IsCompact (Fiber f y) → (Fiber f y).Countable) →
    MixedCodeExistence f

def codeSetoid (f : X → Y) (h : X → Z) : Setoid X where
  r a b := f a = f b ∧ h a = h b
  iseqv := {
    refl := fun _ => ⟨rfl, rfl⟩
    symm := fun hab => ⟨hab.1.symm, hab.2.symm⟩
    trans := fun hab hbc => ⟨hab.1.trans hbc.1, hab.2.trans hbc.2⟩
  }

def codeCollapse (f : X → Y) (h : X → Z) : X → Quotient (codeSetoid f h) :=
  @Quotient.mk' X (codeSetoid f h)

def codeInduced (f : X → Y) (h : X → Z) : Quotient (codeSetoid f h) → Y :=
  Quotient.lift f (fun _ _ he => he.1)

def readCode (f : X → Y) (h : X → Z) : Quotient (codeSetoid f h) → Z :=
  Quotient.lift h (fun _ _ he => he.2)

omit [MetricSpace X] [TopologicalSpace Y] [MetricSpace Z] in
theorem codeCollapse_eq_iff {f : X → Y} {h : X → Z} {a b : X} :
    codeCollapse f h a = codeCollapse f h b ↔ f a = f b ∧ h a = h b := by
  change @Quotient.mk X (codeSetoid f h) a = @Quotient.mk X (codeSetoid f h) b ↔
    (codeSetoid f h).r a b
  exact ⟨Quotient.exact, Quotient.sound⟩

theorem P84_under_fiber_code {f : X → Y} {h : X → Z}
    (hc : Continuous f) (hf : IsClosedMap f) (hs : Function.Surjective f)
    (hh : FiberCode f h) :
    T2Space (Quotient (codeSetoid f h)) ∧ IsProperMap (codeCollapse f h) ∧
      Continuous (codeInduced f h) ∧ IsClosedMap (codeInduced f h) ∧
      Function.Surjective (codeInduced f h) ∧
      ∀ y, (Fiber (codeInduced f h) y).Countable := by
  have hq : IsQuotientMap (codeCollapse f h) :=
    @isQuotientMap_quotient_mk' X _ (codeSetoid f h)
  have hqcl : IsClosedMap (codeCollapse f h) := by
    intro A hA
    apply hq.isClosed_preimage.mp
    convert closed_code_saturation hc hf hh.continuous_code hh.closed_slice hA using 1
    ext a
    change (∃ b ∈ A, codeCollapse f h b = codeCollapse f h a) ↔
      ∃ b ∈ A, f b = f a ∧ h b = h a
    exact ⟨fun ⟨b, hb, he⟩ => ⟨b, hb, codeCollapse_eq_iff.mp he⟩,
      fun ⟨b, hb, he⟩ => ⟨b, hb, codeCollapse_eq_iff.mpr he⟩⟩
  have hK : ∀ z, IsCompact (codeCollapse f h ⁻¹' {z}) := by
    intro z
    refine Quotient.inductionOn z ?_
    intro a
    convert hh.compact_cell a using 1
    ext b
    change codeCollapse f h b = codeCollapse f h a ↔ f b = f a ∧ h b = h a
    exact codeCollapse_eq_iff
  have hcomp : codeInduced f h ∘ codeCollapse f h = f := rfl
  refine ⟨hausdorff_of_closed_compact_fibers hq.surjective hqcl hK,
    isProperMap_iff_isClosedMap_and_compact_fibers.mpr ⟨hq.continuous, hqcl, hK⟩,
    hq.continuous_iff.mpr (hcomp.symm ▸ hc), ?_, ?_, ?_⟩
  · intro A hA
    convert hf (codeCollapse f h ⁻¹' A) (hA.preimage hq.continuous) using 1
    ext y
    constructor
    · rintro ⟨z, hz, he⟩
      obtain ⟨x, rfl⟩ := hq.surjective z
      exact ⟨x, hz, he⟩
    · rintro ⟨x, hx, he⟩
      exact ⟨codeCollapse f h x, hx, he⟩
  · intro y
    obtain ⟨x, rfl⟩ := hs y
    exact ⟨codeCollapse f h x, rfl⟩
  · intro y
    have hm : MapsTo (readCode f h) (Fiber (codeInduced f h) y) (h '' Fiber f y) := by
      intro z hz
      obtain ⟨x, rfl⟩ := hq.surjective z
      exact ⟨x, hz, rfl⟩
    have hi : InjOn (readCode f h) (Fiber (codeInduced f h) y) := by
      intro a ha b hb he
      obtain ⟨x, rfl⟩ := hq.surjective a
      obtain ⟨w, rfl⟩ := hq.surjective b
      have hx : f x = y := ha
      have hw : f w = y := hb
      exact codeCollapse_eq_iff.mpr ⟨hx.trans hw.symm, he⟩
    exact hm.countable_of_injOn hi (hh.countable_slice y)

theorem P84_metrizable_of_fiber_code_secondCountable [SecondCountableTopology X]
    {f : X → Y} {h : X → Z} (hc : Continuous f) (hf : IsClosedMap f)
    (hs : Function.Surjective f) (hh : FiberCode f h) :
    TopologicalSpace.MetrizableSpace (Quotient (codeSetoid f h)) ∧
      Continuous (codeInduced f h) ∧ IsClosedMap (codeInduced f h) ∧
      Function.Surjective (codeInduced f h) ∧
      ∀ y, (Fiber (codeInduced f h) y).Countable := by
  obtain ⟨hT2, hproper, hg⟩ := P84_under_fiber_code hc hf hs hh
  letI := hT2
  obtain ⟨hqc, hqcl, hK⟩ := isProperMap_iff_isClosedMap_and_compact_fibers.mp hproper
  have hq : IsQuotientMap (codeCollapse f h) :=
    @isQuotientMap_quotient_mk' X _ (codeSetoid f h)
  letI := normal_of_closed_surjection hqc hqcl hq.surjective
  letI := secondCountable_of_closed_compact_fibers hqc hqcl hq.surjective hK
  exact ⟨inferInstance, hg⟩

#print axioms P84_under_fiber_code
#print axioms P84_metrizable_of_fiber_code_secondCountable

end P84FiberCode
