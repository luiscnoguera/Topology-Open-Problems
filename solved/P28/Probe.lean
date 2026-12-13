open Set
theorem recoverOrder {A : Set ℝ} (q : A → ℝ) (h : Monotone q)
    {x y : A} (hlt : q x < q y) : x < y := by
  show_term bridge_discover
theorem forceCompatible {I : Type} [PartialOrder I] (M : Set I)
    (hm : ∀ i ∈ M, ∀ j ∈ M, i ≤ j ∨ j ≤ i) (a b : I)
    (ha : a ∈ M) (hb : b ∈ M) : a ≤ b ∨ b ≤ a := by
  show_term bridge_discover
