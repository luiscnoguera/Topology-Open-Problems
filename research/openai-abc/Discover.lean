theorem combineFactorBounds (s r : ℝ) (hs : s ≤ s * r) (hr : r ≤ s * r) :
    max s r ≤ s * r := by
  show_term bridge_discover
#print axioms combineFactorBounds
