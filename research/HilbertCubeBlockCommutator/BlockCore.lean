import Mathlib

namespace HilbertCubeBlockCommutator

variable {X : Type*}

def shift (x : ℤ → X) (j : ℤ) : X := x (j - 1)
def unshift (x : ℤ → X) (j : ℤ) : X := x (j + 1)
def reflectZero (x : ℤ → X) (j : ℤ) : X := x (-j)
def reflectOne (x : ℤ → X) (j : ℤ) : X := x (1 - j)

theorem reflectZero_involution (x : ℤ → X) :
    reflectZero (reflectZero x) = x := by
  funext j
  simp [reflectZero]

theorem reflectOne_involution (x : ℤ → X) :
    reflectOne (reflectOne x) = x := by
  funext j
  have h : 1 - (1 - j) = j := by omega
  simp [reflectOne, h]

theorem shift_from_reflections (x : ℤ → X) :
    reflectOne (reflectZero x) = shift x := by
  funext j
  have h : -(1 - j) = j - 1 := by omega
  simp [reflectOne, reflectZero, shift, h]

def halfAction (h : X ≃ X) (x : ℤ → X) (j : ℤ) : X :=
  if 0 ≤ j then h (x j) else x j

theorem block_commutator (h : X ≃ X) (x : ℤ → X) (j : ℤ) :
    halfAction h (shift (halfAction h.symm (unshift x))) j =
      if j = 0 then h (x j) else x j := by
  by_cases hj : j = 0
  · subst j
    simp [halfAction, shift, unshift]
  · by_cases hp : 0 ≤ j
    · have hp' : 0 ≤ j - 1 := by omega
      simp [halfAction, shift, unshift, hj, hp, hp']
    · have hp' : ¬ 0 ≤ j - 1 := by omega
      simp [halfAction, shift, unshift, hj, hp, hp']

theorem kernel_cancellation {G H : Type*} [Group G] [Group H]
    (rho : G →* H) (p t : G) (ht : rho t = 1) :
    rho (p * t * p⁻¹ * t⁻¹) = 1 := by
  simp [ht]

#print axioms reflectZero_involution
#print axioms reflectOne_involution
#print axioms shift_from_reflections
#print axioms block_commutator
#print axioms kernel_cancellation

end HilbertCubeBlockCommutator
