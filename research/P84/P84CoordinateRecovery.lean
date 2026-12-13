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

end P84CoordinateRecovery
