import Mathlib

open Set

-- Exact remaining compact-class relation goal. No candidate relation or
-- desired answer lemma supplied. This is a detector input, not a certificate.
theorem P84_mixed_coordinate_selection {X Y : Type*}
    [MetricSpace X] [TopologicalSpace Y] [T2Space Y]
    (f : X → Y) (hc : Continuous f) (hf : IsClosedMap f)
    (hs : Function.Surjective f)
    (hmixed : ∀ y, IsCompact (f ⁻¹' {y}) ∨ (f ⁻¹' {y}).Countable) :
    ∃ r : Setoid X,
      (∀ a b, r.r a b → f a = f b) ∧
      (∀ a, IsCompact {b | r.r a b}) ∧
      (∀ A : Set X, IsClosed A → IsClosed {a | ∃ b ∈ A, r.r a b}) ∧
      ∀ y, ((@Quotient.mk' X r) '' (f ⁻¹' {y})).Countable := by
  show_term bridge_discover

#print axioms P84_mixed_coordinate_selection
