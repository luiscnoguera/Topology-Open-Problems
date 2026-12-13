theorem preservePrecisionUnderProduct (b b' l : ℝ)
    (hb : b ≤ b') (hl : 0 ≤ l) : b * l ≤ b' * l := by
  show_term bridge_frontier [mul_le_mul_of_nonneg_right]
#print axioms preservePrecisionUnderProduct
