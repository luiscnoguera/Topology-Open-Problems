import P84TransitiveContact

open Set Filter Topology
open P84CompactCapture P84TransitiveContact

namespace P84CoordinateRecovery

variable {X Y : Type*} [MetricSpace X] [TopologicalSpace Y]

/-- Proposed (false in general) raw-contact stratum assertion. The counterexample
is in P84DenseContactObstruction.md. This is a proposition, not an axiom. -/
def HasPriorityContactStrata (f : X → Y) : Prop :=
  ∃ A : ℕ → Set X,
    (∀ n, IsClosed (A n)) ∧
    (∀ n, TransitiveContact (fun x : A n => f x)) ∧
    ∀ y, (Fiber f y \ (⋃ n, A n)).Countable

/-- The genuine remaining perfect-factor construction goal for mixed fibers.
No existence claim is made here. -/
def HasCompatibleCompactRelation (f : X → Y) : Prop :=
  ∃ r : Setoid X,
    (∀ a b, r.r a b → f a = f b) ∧
    (∀ a, IsCompact {b | r.r a b}) ∧
    (∀ A : Set X, IsClosed A → IsClosed {a | ∃ b ∈ A, r.r a b}) ∧
    ∀ y, ((@Quotient.mk' X r) '' Fiber f y).Countable

variable {Z : Type*} [TopologicalSpace Z]

/-- Relative closedness of the coordinate map on each original fiber. -/
def RelativeClosed (f : X → Y) (h : X → Z) : Prop :=
  ∀ y (A : Set X), IsClosed A →
    closure (h '' (A ∩ Fiber f y)) ∩ (h '' Fiber f y) ⊆
      h '' (A ∩ Fiber f y)

/-- Sufficient coordinate selection target; compactness and relative closedness
are automatic on compact fibers and countability is automatic on countable
fibers. This is a proposition, not an existence theorem. -/
def GoodCoordinate (f : X → Y) (h : X → Z) : Prop :=
  Continuous h ∧
    (∀ y z, IsCompact (Fiber f y ∩ h ⁻¹' {z})) ∧
    RelativeClosed f h ∧
    ∀ y, (h '' Fiber f y).Countable

def CoordinateRel (f : X → Y) (h : X → Z) (a b : X) : Prop :=
  f a = f b ∧ h a = h b

/-- Proposed independent replay: the coordinate relation gives closed saturation.
The same-label case uses relative closedness; the foreign-label case uses
closed-map compact capture. No transitivity-of-raw-contact assumption. -/
theorem closed_coordinate_saturation [T2Space Z] {f : X → Y} {h : X → Z}
    (hc : Continuous f) (hf : IsClosedMap f) (hh : Continuous h)
    (hloc : RelativeClosed f h)
    {A : Set X} (hA : IsClosed A) :
    IsClosed {a | ∃ b ∈ A, CoordinateRel f h a b} := by
  apply IsSeqClosed.isClosed
  intro u a hu hlim
  choose v hv hr using hu
  by_cases hforeign : ∃ᶠ n in atTop, f (u n) ≠ f a
  · obtain ⟨ψ, hψ, hneq⟩ := extraction_of_frequently_atTop hforeign
    have huψ := hlim.comp hψ.tendsto_atTop
    have hflim : Tendsto (f ∘ (v ∘ ψ)) atTop (𝓝 (f a)) := by
      rw [show f ∘ (v ∘ ψ) = f ∘ (u ∘ ψ) from
        funext fun i => (hr (ψ i)).1.symm]
      exact (hc.tendsto a).comp huψ
    obtain ⟨b, φ, hb, hφ, hvlim⟩ :=
      label_limit_subsequence hf hflim
        (fun n he => hneq n ((hr (ψ n)).1.trans he))
    have hcodeU : Tendsto (fun n => h (u (ψ (φ n)))) atTop (𝓝 (h a)) :=
      (hh.tendsto a).comp (huψ.comp hφ.tendsto_atTop)
    have hcodeV : Tendsto (fun n => h (v (ψ (φ n)))) atTop (𝓝 (h b)) :=
      (hh.tendsto b).comp hvlim
    have heq : (fun n => h (u (ψ (φ n)))) =
        (fun n => h (v (ψ (φ n)))) :=
      funext fun n => (hr (ψ (φ n))).2
    rw [heq] at hcodeU
    exact ⟨b, hA.mem_of_tendsto hvlim
      (Eventually.of_forall fun n => hv (ψ (φ n))),
      hb.symm, tendsto_nhds_unique hcodeU hcodeV⟩
  · have hsame : ∀ᶠ n in atTop, f (u n) = f a := by
      simpa using not_frequently.mp hforeign
    have hmem : ∀ᶠ n in atTop, h (u n) ∈ h '' (A ∩ Fiber f (f a)) :=
      hsame.mono fun n hn =>
        ⟨v n, ⟨hv n, (hr n).1.symm.trans hn⟩, (hr n).2.symm⟩
    have hcl : h a ∈ closure (h '' (A ∩ Fiber f (f a))) :=
      mem_closure_of_tendsto ((hh.tendsto a).comp hlim) hmem
    have him : h a ∈ h '' Fiber f (f a) := ⟨a, rfl, rfl⟩
    obtain ⟨b, hb, he⟩ := hloc (f a) A hA ⟨hcl, him⟩
    exact ⟨b, hb.1, (show f b = f a from hb.2).symm, he.symm⟩

#print axioms closed_coordinate_saturation

def coordinateSetoid (f : X → Y) (h : X → Z) : Setoid X where
  r := CoordinateRel f h
  iseqv := {
    refl := fun _ => ⟨rfl, rfl⟩
    symm := fun e => ⟨e.1.symm, e.2.symm⟩
    trans := fun e₁ e₂ => ⟨e₁.1.trans e₂.1, e₁.2.trans e₂.2⟩
  }

noncomputable def coordinateCollapse (f : X → Y) (h : X → Z) :
    X → Quotient (coordinateSetoid f h) := @Quotient.mk' X (coordinateSetoid f h)

noncomputable def coordinateInduced (f : X → Y) (h : X → Z) :
    Quotient (coordinateSetoid f h) → Y :=
  Quotient.lift f (fun _ _ e => e.1)

noncomputable def coordinateCode (f : X → Y) (h : X → Z) :
    Quotient (coordinateSetoid f h) → Z :=
  Quotient.lift h (fun _ _ e => e.2)

omit [MetricSpace X] [TopologicalSpace Y] [TopologicalSpace Z] in
theorem coordinateCollapse_eq_iff {f : X → Y} {h : X → Z} {a b : X} :
    coordinateCollapse f h a = coordinateCollapse f h b ↔ CoordinateRel f h a b := by
  change @Quotient.mk X (coordinateSetoid f h) a = @Quotient.mk X (coordinateSetoid f h) b ↔
    (coordinateSetoid f h).r a b
  exact ⟨Quotient.exact, Quotient.sound⟩

/-- The integrated conditional theorem. No contact transitivity is used. -/
theorem coordinate_perfect_factor [T2Space Z] {f : X → Y} {h : X → Z}
    (hc : Continuous f) (hf : IsClosedMap f) (hs : Function.Surjective f)
    (hg : GoodCoordinate f h) :
    T2Space (Quotient (coordinateSetoid f h)) ∧
    IsProperMap (coordinateCollapse f h) ∧
    Continuous (coordinateInduced f h) ∧ IsClosedMap (coordinateInduced f h) ∧
    Function.Surjective (coordinateInduced f h) ∧
    ∀ y, (Fiber (coordinateInduced f h) y).Countable := by
  have hq : IsQuotientMap (coordinateCollapse f h) :=
    @isQuotientMap_quotient_mk' X _ (coordinateSetoid f h)
  have hqcl : IsClosedMap (coordinateCollapse f h) := by
    intro A hA
    apply hq.isClosed_preimage.mp
    convert closed_coordinate_saturation hc hf hg.1 hg.2.2.1 hA using 1
    ext a
    change (∃ b ∈ A, coordinateCollapse f h b = coordinateCollapse f h a) ↔
      ∃ b ∈ A, CoordinateRel f h a b
    constructor
    · rintro ⟨b, hb, he⟩
      exact ⟨b, hb, coordinateCollapse_eq_iff.mp he.symm⟩
    · rintro ⟨b, hb, he⟩
      exact ⟨b, hb, (coordinateCollapse_eq_iff.mpr he).symm⟩
  have hK : ∀ z, IsCompact (coordinateCollapse f h ⁻¹' {z}) := by
    intro z
    refine Quotient.inductionOn z ?_
    intro a
    convert hg.2.1 (f a) (h a) using 1
    ext b
    change coordinateCollapse f h b = coordinateCollapse f h a ↔ f b = f a ∧ h b = h a
    exact coordinateCollapse_eq_iff
  have hcomp : coordinateInduced f h ∘ coordinateCollapse f h = f := rfl
  refine ⟨hausdorff_of_closed_compact_fibers hq.surjective hqcl hK,
    isProperMap_iff_isClosedMap_and_compact_fibers.mpr ⟨hq.continuous, hqcl, hK⟩,
    hq.continuous_iff.mpr (hcomp.symm ▸ hc), ?_, ?_, ?_⟩
  · intro A hA
    convert hf (coordinateCollapse f h ⁻¹' A) (hA.preimage hq.continuous) using 1
    ext y
    constructor
    · rintro ⟨z, hz, he⟩
      obtain ⟨x, rfl⟩ := hq.surjective z
      exact ⟨x, hz, he⟩
    · rintro ⟨x, hx, he⟩
      exact ⟨coordinateCollapse f h x, hx, he⟩
  · intro y
    obtain ⟨x, rfl⟩ := hs y
    exact ⟨coordinateCollapse f h x, rfl⟩
  · intro y
    have hm : MapsTo (coordinateCode f h) (Fiber (coordinateInduced f h) y)
        (h '' Fiber f y) := by
      intro z hz
      obtain ⟨a, rfl⟩ := hq.surjective z
      exact ⟨a, hz, rfl⟩
    have hi : InjOn (coordinateCode f h) (Fiber (coordinateInduced f h) y) := by
      intro z hz w hw he
      obtain ⟨a, rfl⟩ := hq.surjective z
      obtain ⟨b, rfl⟩ := hq.surjective w
      exact coordinateCollapse_eq_iff.mpr
        ⟨(show f a = y from hz).trans (show f b = y from hw).symm, he⟩
    exact hm.countable_of_injOn hi (hg.2.2.2 y)

theorem coordinate_metrizable_factor_of_secondCountable [SecondCountableTopology X]
    [T2Space Z] {f : X → Y} {h : X → Z}
    (hc : Continuous f) (hf : IsClosedMap f) (hs : Function.Surjective f)
    (hg : GoodCoordinate f h) :
    TopologicalSpace.MetrizableSpace (Quotient (coordinateSetoid f h)) ∧
    Continuous (coordinateInduced f h) ∧ IsClosedMap (coordinateInduced f h) ∧
    Function.Surjective (coordinateInduced f h) ∧
    ∀ y, (Fiber (coordinateInduced f h) y).Countable := by
  obtain ⟨hT2, hproper, hrest⟩ := coordinate_perfect_factor hc hf hs hg
  letI := hT2
  obtain ⟨hqc, hqcl, hK⟩ := isProperMap_iff_isClosedMap_and_compact_fibers.mp hproper
  have hq : IsQuotientMap (coordinateCollapse f h) :=
    @isQuotientMap_quotient_mk' X _ (coordinateSetoid f h)
  letI := normal_of_closed_surjection hqc hqcl hq.surjective
  letI := secondCountable_of_closed_compact_fibers hqc hqcl hq.surjective hK
  exact ⟨inferInstance, hrest⟩

#print axioms coordinateCollapse_eq_iff
#print axioms coordinate_perfect_factor
#print axioms coordinate_metrizable_factor_of_secondCountable

end P84CoordinateRecovery
