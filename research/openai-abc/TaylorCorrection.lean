import Mathlib

namespace OpenAIABCAppendix

open scoped BigOperators

/-- Nilpotent substitution: a polynomial sees only powers below b. -/
theorem taylor_coefficients_reduce {R : Type*} [CommRing R] {x : R} {b : ℕ}
    (hxb : x ^ b = 0) (s : Finset ℕ) (f c : ℕ → R)
    (hc : ∀ k < b, c k = x ^ k) :
    (∑ k ∈ s, f k * x ^ k) = ∑ k ∈ s, f k * (if k < b then c k else 0) := by
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : k < b
  · rw [if_pos hk, hc k hk]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hk)
    rw [if_neg hk, pow_add, hxb, zero_mul]

/-- The congruence part of the Taylor correction in Lemma 4.2.
Coefficients must be integral at the simulation prime; this version uses integer coefficients.
No Hermite matrix, invertibility, height estimate or rank estimate is asserted. -/
theorem taylor_correction_congruence (p b : ℕ) (x : ℤ) (hx : (p : ℤ) ∣ x)
    (s : Finset ℕ) (f c : ℕ → ℤ)
    (hc : ∀ k < b, c k ≡ x ^ k [ZMOD ((p ^ b : ℕ) : ℤ)]) :
    (∑ k ∈ s, f k * x ^ k) ≡
      (∑ k ∈ s, f k * (if k < b then c k else 0)) [ZMOD ((p ^ b : ℕ) : ℤ)] := by
  let m := p ^ b
  have hxdvd : (m : ℤ) ∣ x ^ b := by
    simpa [m] using pow_dvd_pow_of_dvd hx b
  have hxm : x ^ b ≡ 0 [ZMOD (m : ℤ)] := Int.modEq_zero_iff_dvd.mpr hxdvd
  have hx0 := (ZMod.intCast_eq_intCast_iff _ _ m).mpr hxm
  push_cast at hx0
  apply (ZMod.intCast_eq_intCast_iff _ _ m).mp
  push_cast
  exact taylor_coefficients_reduce hx0 s (fun k => (f k : ZMod m))
    (fun k => (c k : ZMod m)) (fun k hk => by
      have hh := (ZMod.intCast_eq_intCast_iff _ _ m).mpr (hc k hk)
      push_cast at hh
      exact hh)

-- One common certificate is a strictly stronger requirement than one per label.
theorem common_certificate_control :
    (∀ i : Bool, ∃ G : Bool, G = i) ∧ ¬ (∃ G : Bool, ∀ i : Bool, G = i) := by
  constructor
  · intro i
    exact ⟨i, rfl⟩
  · rintro ⟨G, h⟩
    have he := (h false).symm.trans (h true)
    contradiction

#print axioms taylor_coefficients_reduce
#print axioms taylor_correction_congruence
#print axioms common_certificate_control

end OpenAIABCAppendix
