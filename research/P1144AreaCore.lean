import Mathlib

namespace P1144AreaCore

abbrev H := ℝ × ℝ × ℝ

noncomputable def mul (a b : H) : H :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2 + (a.1 * b.2.1 - a.2.1 * b.1) / 2)

def inv (a : H) : H := (-a.1, -a.2.1, -a.2.2)

def one : H := (0,0,0)

theorem mul_assoc (a b c : H) : mul (mul a b) c = mul a (mul b c) := by
  rcases a with ⟨ax,ay,az⟩
  rcases b with ⟨bx,byy,bz⟩
  rcases c with ⟨cx,cy,cz⟩
  simp only [mul, Prod.mk.injEq]
  constructor
  · ring
  constructor <;> ring

theorem mul_right_inverse (a : H) : mul a (inv a) = one := by
  rcases a with ⟨x,y,z⟩
  simp only [mul, inv, one, Prod.mk.injEq]
  constructor
  · ring
  constructor <;> ring

/-- Reversing two horizontal moves changes the central coordinate. -/
theorem rectangle_commutator (x y : ℝ) :
    mul (mul (mul (x,0,0) (0,y,0)) (-x,0,0)) (0,-y,0) = (0,0,x*y) := by
  simp only [mul, Prod.mk.injEq]
  constructor
  · ring
  constructor <;> ring

/-- Area increments use chronological (later on left) multiplication. -/
theorem chronological_area_recovery (p q : ℝ × ℝ) (l m A B : ℝ) :
    mul (q.1,q.2,m-B/2) (p.1,p.2,l-A/2) =
      (p.1+q.1,p.2+q.2,l+m-(A+B+p.1*q.2-p.2*q.1)/2) := by
  simp only [mul, Prod.mk.injEq]
  constructor
  · ring
  constructor <;> ring

/-- The area term cancels a constant right normalization of the offset. -/
theorem normalization_cancels (c w1 w2 dx dy : ℝ) :
    (c+(dx*w2-dy*w1)/2)+(w1*dy-w2*dx)/2 = c := by ring

#print axioms mul_assoc
#print axioms mul_right_inverse
#print axioms rectangle_commutator
#print axioms chronological_area_recovery
#print axioms normalization_cancels
end P1144AreaCore
