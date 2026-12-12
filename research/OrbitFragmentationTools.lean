import Lean

namespace TopologyResearchTools

/-- A bound on label distance dominates physical error on the whole window. -/
theorem orbit_metric_shadow {T L Y : Type}
    (F : T → L → Y) (rho : L → L → Nat) (d : Y → Y → Nat)
    (a : L) (p : T → L) (eps : Nat)
    (dom : ∀ t x y, d (F t x) (F t y) ≤ rho x y)
    (budget : ∀ t, rho (p t) a ≤ eps) :
    ∀ t, d (F t (p t)) (F t a) ≤ eps :=
  fun t => Nat.le_trans (dom t (p t) a) (budget t)

def sumBudget (w : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => sumBudget w n + w n

/-- A path of label or ambient-map values has its entire displacement controlled
    by summing bounds in a single metric. -/
theorem displacement_sum {A : Type} (d : A → A → Nat)
    (refl : ∀ x, d x x=0)
    (tri : ∀ x y z, d x z ≤ d x y + d y z)
    (v : Nat → A) (w : Nat → Nat)
    (h : ∀ n, d (v n) (v (n+1)) ≤ w n) (N : Nat) :
    d (v 0) (v N) ≤ sumBudget w N := by
  induction N with
  | zero => simp [sumBudget, refl]
  | succ n ih =>
    have htri := tri (v 0) (v n) (v (n+1))
    have hn := h n
    simp only [sumBudget]
    omega

/-- A translation orbit has uniquely recoverable labels. Integer component
    calculation; the written construction works in real vectors by cancellation. -/
theorem translation_label (a b x : Int) (h : x+a=x+b) : a=b := by omega

theorem translated_endpoints_match (p x : Int) : x+(p-x)=p := by omega

/-- Moving on a support is bounded by its diameter, provided the map fixes the
    exterior and preserves the support. -/
theorem support_displacement {A : Type} (S : A → Prop) (e : A → A)
    (d : A → A → Nat) (C : Nat) (refl : ∀ x, d x x=0)
    (outside : ∀ x, ¬ S x → e x=x) (inside : ∀ x, S x → S (e x))
    (diam : ∀ x y, S x → S y → d x y ≤ C) :
    ∀ x, d (e x) x ≤ C := by
  intro x
  by_cases hx : S x
  · exact diam (e x) x (inside x hx) hx
  · rw [outside x hx, refl]
    exact Nat.zero_le _

/-- For the inverse of a post-composition the right diameter is the pulled-back
    support, not the physical support. Here V is the preceding inverse. -/
theorem pulled_back_budget {A : Type} (S : A → Prop) (inverseStep V : A → A)
    (d : A → A → Nat) (C : Nat) (refl : ∀ x, d x x=0)
    (outside : ∀ x, ¬ S x → inverseStep x=x)
    (inside : ∀ x, S x → S (inverseStep x))
    (diam : ∀ x y, S x → S y → d (V x) (V y) ≤ C) :
    ∀ x, d (V (inverseStep x)) (V x) ≤ C := by
  intro x
  by_cases hx : S x
  · exact diam (inverseStep x) x (inside x hx) hx
  · rw [outside x hx, refl]
    exact Nat.zero_le _

theorem disjoint_relative_maps_commute {A : Type} (S T : A → Prop)
    (f g : A → A) (apart : ∀ x, S x → ¬ T x)
    (fout : ∀ x, ¬ S x → f x=x) (gin : ∀ x, T x → T (g x))
    (gout : ∀ x, ¬ T x → g x=x) (fin : ∀ x, S x → S (f x)) :
    ∀ x, f (g x)=g (f x) := by
  intro x
  by_cases hs : S x
  · rw [gout x (apart x hs), gout (f x) (apart (f x) (fin x hs))]
  · by_cases ht : T x
    · have hgs : ¬ S (g x) := fun h => apart (g x) h (gin x ht)
      rw [fout x hs, fout (g x) hgs]
    · simp only [fout x hs, gout x ht]

#print axioms orbit_metric_shadow
#print axioms displacement_sum
#print axioms translation_label
#print axioms translated_endpoints_match
#print axioms support_displacement
#print axioms pulled_back_budget
#print axioms disjoint_relative_maps_commute

end TopologyResearchTools
