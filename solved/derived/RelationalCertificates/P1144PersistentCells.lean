import Mathlib

namespace P1144PersistentCells

variable {T A X : Type*}

def evolve (H : T → A ≃ X) (t s : T) (x : X) : X :=
  H t ((H s).symm x)

theorem evolution_composition (H : T → A ≃ X) (t s u : T) (x : X) :
    evolve H t u (evolve H u s x) = evolve H t s x := by
  simp [evolve]

theorem labels_unique (H : T → A ≃ X) (t : T) (a b : A)
    (h : H t a = H t b) :
    ∀ s, H s a = H s b := by
  have hab := (H t).injective h
  subst b
  intro s
  rfl

theorem stays_in_label_cell (H : T → A ≃ X) (S : Set A)
    (a : A) (ha : a ∈ S) (t : T) :
    H t a ∈ (H t) '' S := by
  exact ⟨a,ha,rfl⟩

theorem cell_shared_shadow [MetricSpace X] (H : T → A → X)
    (S : Set A) (r : A) (z : T → X) (a b : ℝ)
    (hcell : ∀ l ∈ S, ∀ t, dist (H t l) (H t r) ≤ a)
    (hshadow : ∀ t, dist (H t r) (z t) ≤ b) :
    ∀ l ∈ S, ∀ t, dist (H t l) (z t) ≤ a+b := by
  intro l hl t
  calc
    dist (H t l) (z t) ≤ dist (H t l) (H t r) + dist (H t r) (z t) :=
      dist_triangle _ _ _
    _ ≤ a+b := add_le_add (hcell l hl t) (hshadow t)

theorem periodic_inverse (C H : ℝ → ℝ) (P : ℝ)
    (hinj : Function.Injective C)
    (hInv : ∀ c, C (H c) = c)
    (hC : ∀ x, C (x+P) = C x+1) (c : ℝ) :
    H (c+1) = H c+P := by
  apply hinj
  simp only [hC,hInv]

theorem winding_shift_obstruction (k : ℝ → ℤ) (P : ℝ) (d : ℤ)
    (hconst : ∀ a b, k a = k b)
    (hshift : ∀ t, k (t+P) = k t+1-d) :
    d = 1 := by
  have h := hshift 0
  have hc := hconst (0+P) 0
  omega

#print axioms evolution_composition
#print axioms labels_unique
#print axioms stays_in_label_cell
#print axioms cell_shared_shadow
#print axioms periodic_inverse
#print axioms winding_shift_obstruction

end P1144PersistentCells
