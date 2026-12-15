import Mathlib

namespace SingularHeightRecovery
open Set
variable {B I Q : Type*}

/-- Distinct singular heights force at most one exceptional coordinate. -/
theorem one_exception {C : Type*} (h : I → ℝ)
    (hh : Function.Injective h) (F : I → Set C) (c : C) (t : ℝ)
    (i j : I) (hi : c ∈ F i ∧ t = h i)
    (hj : c ∈ F j ∧ t = h j) : i = j := by
  exact hh (hi.2.symm.trans hj.2)

/-- Two fiber points are equal once all regular coordinates agree
and the sole potentially exceptional coordinate agrees. -/
theorem single_coordinate_recovery (x y : I → Q) (i : I)
    (hreg : ∀ j, j ≠ i → x j = y j)
    (hi : x i = y i) : x = y := by
  funext j
  by_cases h : j = i
  · subst j
    exact hi
  · exact hreg j h

/-- A subspace projecting onto a regular base point contains its
unique fiber point, without any selection hypothesis. -/
theorem capture_singleton (p : Q → B) (L : Set Q) (b : B) (x : Q)
    (_hx : p x = b) (himage : b ∈ p '' L)
    (huniq : ∀ y, p y = b → y = x) : x ∈ L := by
  obtain ⟨y, hy, hpy⟩ := himage
  rwa [huniq y hpy] at hy

/-- If a closed subset contains the regular points approximating each
singular witness, then it contains the whole singular fiber. -/
theorem closed_fiber_capture [TopologicalSpace Q] (L S R : Set Q)
    (hL : IsClosed L) (hR : R ⊆ L) (hS : S ⊆ closure R) :
    S ⊆ L :=
  hS.trans (closure_minimal hR hL)

#print axioms one_exception
#print axioms single_coordinate_recovery
#print axioms capture_singleton
#print axioms closed_fiber_capture

end SingularHeightRecovery
