import Mathlib

/-! Finite kernel for the ten-point Lipschitz extension gap.
Order of points: 0,1,2,3,01,02,03,12,13,23.
Order of base edges: 01,02,03,12,13,23.
All upper-witness weights are numerators with denominator 28.
The lower theorem certifies the exact linear elimination, not the
entire functional-analytic interpretation of the variables. -/
namespace LipschitzCutCompatibility
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem lower_bound
    (a b c d e f g h i j k l m n C : ℝ)
    (h1 : 1 - 2*a - 2*b - 2*c ≤ 0)
    (h2 : 1 - b - c - d - 2*e - f ≤ 0)
    (h3 : 1 - 2*b - 2*c - 2*e - 2*h ≤ 0)
    (h4 : -a - 2*b + 2*e + f - m - 2*n ≤ 0)
    (h5 : -2*b - 2*c + 2*e + 2*h - 4*n ≤ 0)
    (h6 : -2*i - 2*j - 2*k - 2*l + 4*n ≤ 0)
    (h7 : -4*i - 4*l + 2*m + 2*n ≤ 0)
    (h8 : a + 2*b - C/2 ≤ 0)
    (h9 : a + 2*b + 2*c + d - C/2 ≤ 0)
    (h10 : a + 2*b + 2*c - C/2 ≤ 0)
    (h11 : 2*i + j + k + 2*l - C/2 ≤ 0) :
    (15 : ℝ) / 14 ≤ C := by
  linarith only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

def weights : Fin 10 → Fin 10 → Fin 6 → ℕ :=
  ![![![0, 0, 0, 0, 0, 0], ![28, 0, 0, 0, 0, 0], ![0, 28, 0, 0, 0, 0], ![0, 0, 28, 0, 0, 0], ![13, 1, 1, 0, 0, 0], ![1, 13, 1, 0, 0, 0], ![1, 1, 13, 0, 0, 0], ![13, 13, 1, 0, 0, 0], ![13, 1, 13, 0, 0, 0], ![1, 13, 13, 0, 0, 0]], ![![28, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 28, 0, 0], ![0, 0, 0, 0, 28, 0], ![13, 0, 0, 1, 1, 0], ![13, 0, 0, 13, 1, 0], ![13, 0, 0, 1, 13, 0], ![1, 0, 0, 13, 1, 0], ![1, 0, 0, 1, 13, 0], ![1, 0, 0, 13, 13, 0]], ![![0, 28, 0, 0, 0, 0], ![0, 0, 0, 28, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 28], ![0, 13, 0, 13, 0, 1], ![0, 13, 0, 1, 0, 1], ![0, 13, 0, 1, 0, 13], ![0, 1, 0, 13, 0, 1], ![0, 1, 0, 13, 0, 13], ![0, 1, 0, 1, 0, 13]], ![![0, 0, 28, 0, 0, 0], ![0, 0, 0, 0, 28, 0], ![0, 0, 0, 0, 0, 28], ![0, 0, 0, 0, 0, 0], ![0, 0, 13, 0, 13, 1], ![0, 0, 13, 0, 1, 13], ![0, 0, 13, 0, 1, 1], ![0, 0, 1, 0, 13, 13], ![0, 0, 1, 0, 13, 1], ![0, 0, 1, 0, 1, 13]], ![![13, 1, 1, 0, 0, 0], ![13, 0, 0, 1, 1, 0], ![0, 13, 0, 13, 0, 1], ![0, 0, 13, 0, 13, 1], ![0, 0, 0, 0, 0, 0], ![3, 3, 0, 9, 0, 0], ![3, 0, 3, 0, 9, 0], ![3, 9, 0, 3, 0, 0], ![3, 0, 9, 0, 3, 0], ![0, 6, 6, 6, 6, 0]], ![![1, 13, 1, 0, 0, 0], ![13, 0, 0, 13, 1, 0], ![0, 13, 0, 1, 0, 1], ![0, 0, 13, 0, 1, 13], ![3, 3, 0, 9, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 3, 3, 0, 0, 9], ![9, 3, 0, 3, 0, 0], ![6, 0, 6, 6, 0, 6], ![0, 3, 9, 0, 0, 3]], ![![1, 1, 13, 0, 0, 0], ![13, 0, 0, 1, 13, 0], ![0, 13, 0, 1, 0, 13], ![0, 0, 13, 0, 1, 1], ![3, 0, 3, 0, 9, 0], ![0, 3, 3, 0, 0, 9], ![0, 0, 0, 0, 0, 0], ![6, 6, 0, 0, 6, 6], ![9, 0, 3, 0, 3, 0], ![0, 9, 3, 0, 0, 3]], ![![13, 13, 1, 0, 0, 0], ![1, 0, 0, 13, 1, 0], ![0, 1, 0, 13, 0, 1], ![0, 0, 1, 0, 13, 13], ![3, 9, 0, 3, 0, 0], ![9, 3, 0, 3, 0, 0], ![6, 6, 0, 0, 6, 6], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 3, 3, 9], ![0, 0, 0, 3, 9, 3]], ![![13, 1, 13, 0, 0, 0], ![1, 0, 0, 1, 13, 0], ![0, 1, 0, 13, 0, 13], ![0, 0, 1, 0, 13, 1], ![3, 0, 9, 0, 3, 0], ![6, 0, 6, 6, 0, 6], ![9, 0, 3, 0, 3, 0], ![0, 0, 0, 3, 3, 9], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 9, 3, 3]], ![![1, 13, 13, 0, 0, 0], ![1, 0, 0, 13, 13, 0], ![0, 1, 0, 1, 0, 13], ![0, 0, 1, 0, 1, 13], ![0, 6, 6, 6, 6, 0], ![0, 3, 9, 0, 0, 3], ![0, 9, 3, 0, 0, 3], ![0, 0, 0, 3, 9, 3], ![0, 0, 0, 9, 3, 3], ![0, 0, 0, 0, 0, 0]]]

def cuts : Fin 7 → Fin 6 → ℕ :=
  ![![1, 1, 1, 0, 0, 0], ![1, 0, 0, 1, 1, 0], ![0, 1, 0, 1, 0, 1], ![0, 0, 1, 0, 1, 1], ![0, 1, 1, 1, 1, 0], ![1, 0, 1, 1, 0, 1], ![1, 1, 0, 0, 1, 1]]

def twiceDistance : Fin 10 → Fin 10 → ℕ :=
  ![![0, 2, 2, 2, 1, 1, 1, 2, 2, 2], ![2, 0, 2, 2, 1, 2, 2, 1, 1, 2], ![2, 2, 0, 2, 2, 1, 2, 1, 2, 1], ![2, 2, 2, 0, 2, 2, 1, 2, 1, 1], ![1, 1, 2, 2, 0, 1, 1, 1, 1, 2], ![1, 2, 1, 2, 1, 0, 1, 1, 2, 1], ![1, 2, 2, 1, 1, 1, 0, 2, 1, 1], ![2, 1, 1, 2, 1, 1, 2, 0, 1, 1], ![2, 1, 2, 1, 1, 2, 1, 1, 0, 1], ![2, 2, 1, 1, 2, 1, 1, 1, 1, 0]]

def extendedCut (k : Fin 7) (x y : Fin 10) : ℕ :=
  weights x y 0 * cuts k 0 + weights x y 1 * cuts k 1 + weights x y 2 * cuts k 2 + weights x y 3 * cuts k 3 + weights x y 4 * cuts k 4 + weights x y 5 * cuts k 5

def weightSum (x y : Fin 10) : ℕ :=
  weights x y 0 + weights x y 1 + weights x y 2 + weights x y 3 + weights x y 4 + weights x y 5

theorem cut_triangle : ∀ (k : Fin 7) (x y z : Fin 10),
    extendedCut k x z ≤ extendedCut k x y + extendedCut k y z := by
  decide

theorem cut_symmetric : ∀ (k : Fin 7) (x y : Fin 10),
    extendedCut k x y = extendedCut k y x := by decide

theorem cut_diagonal : ∀ (k : Fin 7) (x : Fin 10),
    extendedCut k x x = 0 := by decide

theorem norm_bound : ∀ (x y : Fin 10),
    weightSum x y ≤ 15 * twiceDistance x y := by decide

#print axioms lower_bound
#print axioms cut_triangle
#print axioms cut_symmetric
#print axioms cut_diagonal
#print axioms norm_bound
end LipschitzCutCompatibility
