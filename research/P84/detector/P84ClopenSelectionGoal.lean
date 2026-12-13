-- Unresolved simultaneous selection; not a certified declaration.
-- The label tag is deliberately omitted: this is the narrowed clopen task.
open Set Topology

example {X Y : Type*} [MetricSpace X] [SecondCountableTopology X]
    [TopologicalSpace Y] [T2Space Y]
    (f : X → Y)
    (hc : Continuous f) (hf : IsClosedMap f) (hs : Function.Surjective f)
    (hu : ∀ a b c : X, dist a c ≤ max (dist a b) (dist b c))
    (hm : ∀ y, ¬ IsCompact (f ⁻¹' {y}) → (f ⁻¹' {y}).Countable) :
    ∃ p : X → ℕ → ℕ, Continuous p ∧
      (∀ y, ¬ IsCompact (f ⁻¹' {y}) →
        IsEmbedding (p ∘ (Subtype.val : (f ⁻¹' {y}) → X))) ∧
      (∀ y, IsCompact (f ⁻¹' {y}) → (p '' (f ⁻¹' {y})).Countable) := by
  show_term bridge_discover
