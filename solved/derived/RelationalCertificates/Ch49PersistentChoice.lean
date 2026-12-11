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

end PersistentChoice
