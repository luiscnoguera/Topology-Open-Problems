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

end P84FiberCode
