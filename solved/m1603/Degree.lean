import Mathlib

namespace Madrid
theorem impossible_degree (j : ℕ) (d : ℤ) :
    (2 : ℤ)^j ≠ 2^(j+1) * d := by
  intro h
  rw [pow_succ, mul_assoc] at h
  have he : (2 : ℤ)^j * 1 = 2^j * (2*d) := by rw [mul_one]; exact h
  have h1 := mul_left_cancel₀ (show (2 : ℤ)^j ≠ 0 by positivity) he
  omega

#print axioms impossible_degree
end Madrid
