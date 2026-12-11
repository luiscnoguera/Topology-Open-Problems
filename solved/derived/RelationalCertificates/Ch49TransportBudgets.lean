import Mathlib

namespace TransportBudgets
set_option autoImplicit false
set_option warningAsError true

section Metric
variable {X : Type} [MetricSpace X]

def Moves (f : X → X) (b : ℝ) : Prop := ∀ x, dist (f x) x ≤ b

theorem compose_moves (f g : X → X) (a b : ℝ)
    (hf : Moves f a) (hg : Moves g b) : Moves (f ∘ g) (a+b) := by
  intro x
  exact (dist_triangle (f (g x)) (g x) x).trans (add_le_add (hf (g x)) (hg x))

theorem inverse_moves (f : X ≃ X) (b : ℝ) (hf : Moves f b) :
    Moves f.symm b := by
  intro x
  have h := hf (f.symm x)
  rwa [f.apply_symm_apply,dist_comm] at h

theorem unique_contraction_fixed (f : X → X) (q : ℝ) (hq : q<1)
    (h : ∀ x y, dist (f x) (f y)≤q*dist x y)
    {x y : X} (hx : f x=x) (hy : f y=y) : x=y := by
  have hh := h x y
  rw [hx,hy] at hh
  have hz : dist x y=0 := by
    have hn := dist_nonneg (x:=x) (y:=y)
    by_contra hne
    have hp : 0<dist x y := lt_of_le_of_ne hn (Ne.symm hne)
    nlinarith [mul_pos (sub_pos.mpr hq) hp]
  exact dist_eq_zero.mp hz
end Metric

section Paths
variable {A : Type}

inductive Chain (edge : A → A → ℝ → Prop) : A → A → ℝ → Prop
  | single {x y : A} {b : ℝ} : edge x y b → Chain edge x y b
  | append {x y z : A} {b c : ℝ} : Chain edge x y b → edge y z c → Chain edge x z (b+c)

theorem path_budget (edge cert : A → A → ℝ → Prop)
    (direct : ∀ x y b, edge x y b → cert x y b)
    (comp : ∀ x y z b c, cert x y b → cert y z c → cert x z (b+c))
    {x y : A} {b : ℝ} (h : Chain edge x y b) : cert x y b := by
  induction h with
  | single he => exact direct _ _ _ he
  | append _ he ih => exact comp _ _ _ _ _ ih (direct _ _ _ he)

theorem anchor_pair (cert : A → A → ℝ → Prop)
    (rev : ∀ x y b, cert x y b → cert y x b)
    (comp : ∀ x y z b c, cert x y b → cert y z c → cert x z (b+c))
    (anchor x y : A) (a b : ℝ)
    (hx : cert anchor x a) (hy : cert anchor y b) : cert x y (a+b) :=
  comp _ _ _ _ _ (rev _ _ _ hx) hy
end Paths

theorem c1_budget (a b : ℝ) : 1+(a+b+a*b)=(1+a)*(1+b) := by ring

#print axioms compose_moves
#print axioms inverse_moves
#print axioms unique_contraction_fixed
#print axioms path_budget
#print axioms anchor_pair
#print axioms c1_budget
end TransportBudgets
