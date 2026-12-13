-- Research target for the pinned detector, not a certified declaration.
open Set
universe u v

example {X : Type u} {Y : Type v} [MetricSpace X] [TopologicalSpace Y]
    [T2Space Y] (f : X → Y)
    (hc : Continuous f) (hf : IsClosedMap f) (hs : Function.Surjective f)
    (hm : ∀ y, ¬ IsCompact (f ⁻¹' {y}) → (f ⁻¹' {y}).Countable) :
    ∃ (Z : Type u) (m : MetricSpace Z), letI := m
      ∃ h : X → Z, Continuous h ∧
        (∀ y (A : Set X), IsClosed A → IsClosed (h '' (A ∩ f ⁻¹' {y}))) ∧
        (∀ x, IsCompact {b | f b = f x ∧ h b = h x}) ∧
        (∀ y, (h '' (f ⁻¹' {y})).Countable) := by
  show_term bridge_discover
