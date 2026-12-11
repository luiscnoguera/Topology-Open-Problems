import Mathlib

namespace WitnessKernel

theorem three_gap (u v : ℝ)
    (hu : u < 120 / 1000) (hv : 218 / 1000 < v)
    (hg : v - u < 27 / 100)
    (hgap : v - u - 62 / 1000 < (2 / 100) * (1 + (v - u))) :
    False := by
  linarith

theorem seam_unique {T Y : Type*} (L R : Set T) (s t : T)
    (f g : T → Y) (cover : ∀ x, x ∈ L ∨ x ∈ R)
    (hsL : s ∈ L) (hsR : s ∈ R)
    (hL : (∃ x ∈ L, f x = g x) → ∀ x ∈ L, f x = g x)
    (hR : (∃ x ∈ R, f x = g x) → ∀ x ∈ R, f x = g x)
    (ht : f t = g t) : f = g := by
  have hboth : (∀ x ∈ L, f x = g x) ∧ (∀ x ∈ R, f x = g x) := by
    rcases cover t with htL | htR
    · have hleft := hL ⟨t, htL, ht⟩
      exact ⟨hleft, hR ⟨s, hsR, hleft s hsL⟩⟩
    · have hright := hR ⟨t, htR, ht⟩
      exact ⟨hL ⟨s, hsL, hright s hsR⟩, hright⟩
  funext x
  rcases cover x with hx | hx
  · exact hboth.1 x hx
  · exact hboth.2 x hx

#print axioms three_gap
#print axioms seam_unique

end WitnessKernel
