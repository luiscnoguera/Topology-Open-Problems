open Set
theorem countJoint {X : Type} {f g : X → ℝ} (hf : (range f).Countable)
    (hg : (range g).Countable) : (range f ×ˢ range g).Countable := by
  show_term bridge_discover

theorem countLabels {A : Type} {s : Set A} (hs : s.Countable)
    (rep : A → Set ℝ) : (rep '' s).Countable := by
  show_term bridge_discover
