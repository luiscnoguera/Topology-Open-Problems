import Mathlib

/-- Order-theoretic transfer for draft marginal 302. The two book bounds
and Malliaris–Shelah's equality are inputs, not proved by this theorem. -/
theorem m302_sandwich {p t p_p : Cardinal}
    (hlo : p ≤ p_p) (hhi : p_p ≤ t) (hp_t : p = t) : p_p = t :=
  le_antisymm hhi (hp_t ▸ hlo)

#print axioms m302_sandwich
