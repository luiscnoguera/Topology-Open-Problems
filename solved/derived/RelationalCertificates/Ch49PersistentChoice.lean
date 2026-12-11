import Mathlib

namespace PersistentChoice

variable {D X V : Type*}

def Faithful (C : D → Set X) (R : ℝ → V → X → Prop)
    (d : D) (e : ℝ) (v : V) : Prop :=
  (C d).Nonempty ∧ ∀ x ∈ C d, R e v x

theorem singleton_fidelity (C : D → Set X) (R : ℝ → V → X → Prop)
    (d : D) (e : ℝ) (v : V) (x : X) (h : C d = {x}) :
    Faithful C R d e v ↔ R e v x := by
  simp [Faithful, h]

theorem band_fidelity {C : Set X} {R : ℝ → V → X → Prop}
    {b e : ℝ} {v : V}
    (hb : b < e) (mono : ∀ a t, a < t → ∀ v x, R a v x → R t v x)
    (h : ∀ x ∈ C, R b v x) : ∀ x ∈ C, R e v x := by
  intro x hx
  exact mono b e hb v x (h x hx)

theorem band_pair {a b e : ℝ}
    (ha : a < e) (hb : b < e) (he : 0 < e) : max a b / 2 < e := by
  have hm : max a b < e := max_lt ha hb
  linarith

theorem precision_budget {d₁ d₂ h₁ h₂ h : ℝ}
    (hda : d₁ ≤ h₁ / 4) (hdb : d₂ ≤ h₂ / 4)
    (ha : h₁ ≤ h) (hb : h₂ ≤ h) :
    2 * (d₁ + d₂) ≤ h := by
  linarith

theorem alternating_gap {a b e f : ℝ} (he : 0 < e)
    (hf : f = e / 2)
    (ha : (9 / 5 : ℝ) * e < a)
    (hb : b < -(9 / 5 : ℝ) * f) :
    e < (a - b) / 2 := by
  linarith

#print axioms singleton_fidelity
#print axioms band_fidelity
#print axioms band_pair
#print axioms precision_budget
#print axioms alternating_gap

theorem literal_pair_threshold {a b r d : ℝ} (ha : a < r) (hb : b < r) :
    (∀ e : ℝ, a < e → b < e → e < r → d < e) ↔ d ≤ max a b := by
  constructor
  · intro h
    by_contra hnot
    have hd : max a b < d := lt_of_not_ge hnot
    have hr : max a b < r := max_lt ha hb
    have hm : max a b < min d r := by
      rcases le_total d r with hle | hle
      · simpa [min_eq_left hle] using hd
      · simpa [min_eq_right hle] using hr
    let e := (max a b + min d r) / 2
    have he₁ : max a b < e := by dsimp [e]; linarith
    have he₂ : e < min d r := by dsimp [e]; linarith
    have hde := h e (lt_of_le_of_lt (le_max_left a b) he₁)
      (lt_of_le_of_lt (le_max_right a b) he₁)
      (lt_of_lt_of_le he₂ (min_le_right d r))
    have hed := lt_of_lt_of_le he₂ (min_le_left d r)
    exact (not_lt_of_ge hed.le) hde
  · intro h e hae hbe _
    exact lt_of_le_of_lt h (max_lt hae hbe)

theorem normalized_pair_budget {e D : ℝ} (he : 0 < e) (hD : 0 < D)
    (h : 4 * e < D) : 4 * e ^ 2 / D < e := by
  apply (div_lt_iff₀ hD).2
  have hmul := mul_pos he (show 0 < D - 4 * e by linarith)
  nlinarith

#print axioms literal_pair_threshold
#print axioms normalized_pair_budget

end PersistentChoice
