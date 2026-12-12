import Mathlib

/-! Reversible minima, invariant-fiber maps and marked cell gluing.
Continuity and the Filippov upper-limit arguments are written in
P1144-fiber-ordered-reconstruction.md. -/
namespace P1144FiberOrder

theorem strict_min {f g : ℝ → ℝ} (hf : StrictMono f) (hg : StrictMono g) :
    StrictMono (fun x => min (f x) (g x)) := by
  intro x y hxy
  by_cases h : f y ≤ g y
  · rw [min_eq_left h]
    exact (min_le_left (f x) (g x)).trans_lt (hf hxy)
  · rw [min_eq_right (le_of_not_ge h)]
    exact (min_le_right (f x) (g x)).trans_lt (hg hxy)

theorem min_inverse_right (f g : ℝ ≃ ℝ)
    (hf : StrictMono f) (hg : StrictMono g) (y : ℝ) :
    min (f (max (f.symm y) (g.symm y)))
        (g (max (f.symm y) (g.symm y))) = y := by
  by_cases h : f.symm y ≤ g.symm y
  · rw [max_eq_right h]
    have hh := hf.monotone h
    rw [Equiv.apply_symm_apply] at hh
    rw [Equiv.apply_symm_apply, min_eq_right hh]
  · have h' : g.symm y ≤ f.symm y := le_of_not_ge h
    rw [max_eq_left h']
    have hh := hg.monotone h'
    rw [Equiv.apply_symm_apply] at hh
    rw [Equiv.apply_symm_apply, min_eq_left hh]

def minEquiv (f g : ℝ ≃ ℝ) (hf : StrictMono f) (hg : StrictMono g) :
    ℝ ≃ ℝ where
  toFun x := min (f x) (g x)
  invFun y := max (f.symm y) (g.symm y)
  left_inv := by
    intro x
    apply (strict_min hf hg).injective
    exact min_inverse_right f g hf hg _
  right_inv := min_inverse_right f g hf hg

theorem minEquiv_strict (f g : ℝ ≃ ℝ) (hf : StrictMono f) (hg : StrictMono g) :
    StrictMono (minEquiv f g hf hg) :=
  strict_min hf hg

theorem minEquiv_inverse (f g : ℝ ≃ ℝ) (hf : StrictMono f) (hg : StrictMono g)
    (y : ℝ) :
    (minEquiv f g hf hg).symm y = max (f.symm y) (g.symm y) := rfl

/-- A nonempty finite list represented by the first n+1 members of F.
The recursive output includes the actual inverse, not just injectivity. -/
def finiteMin (F : ℕ → ℝ ≃ ℝ) (hF : ∀ k, StrictMono (F k)) :
    (n : ℕ) → {e : ℝ ≃ ℝ // StrictMono e}
  | 0 => ⟨F 0, hF 0⟩
  | n+1 =>
    let prev := finiteMin F hF n
    ⟨minEquiv prev.val (F (n+1)) prev.property (hF (n+1)),
     minEquiv_strict _ _ _ _⟩

theorem finiteMin_step (F : ℕ → ℝ ≃ ℝ) (hF : ∀ k, StrictMono (F k))
    (n : ℕ) (x : ℝ) :
    (finiteMin F hF (n+1)).val x =
      min ((finiteMin F hF n).val x) (F (n+1) x) := rfl

theorem finiteMin_coverage (F : ℕ → ℝ ≃ ℝ) (hF : ∀ k, StrictMono (F k))
    (n : ℕ) (z : ℝ) :
    (finiteMin F hF n).val ((finiteMin F hF n).val.symm z) = z :=
  Equiv.apply_symm_apply _ _

def fiberEquiv {Y : Type*} (F : Y → ℝ ≃ ℝ) : (Y × ℝ) ≃ (Y × ℝ) where
  toFun p := (p.1, F p.1 p.2)
  invFun p := (p.1, (F p.1).symm p.2)
  left_inv := by intro p; simp
  right_inv := by intro p; simp

theorem fiberEquiv_preserves {Y : Type*} (F : Y → ℝ ≃ ℝ) (p : Y × ℝ) :
    (fiberEquiv F p).1 = p.1 := rfl

theorem fiberEquiv_roundtrip {Y : Type*} (F : Y → ℝ ≃ ℝ) (p : Y × ℝ) :
    (fiberEquiv F).symm (fiberEquiv F p) = p :=
  Equiv.symm_apply_apply _ _

def pathMin {T : Type*} (F : ℕ → T → ℝ) : ℕ → T → ℝ
  | 0 => F 0
  | n+1 => fun t => min (pathMin F n t) (F (n+1) t)

theorem finite_lattice_membership {T : Type*} (Z : (T → ℝ) → Prop)
    (closedMin : ∀ f g, Z f → Z g → Z (fun t => min (f t) (g t)))
    (F : ℕ → T → ℝ) (hF : ∀ k, Z (F k)) (n : ℕ) :
    Z (pathMin F n) := by
  induction n with
  | zero => exact hF 0
  | succ n ih => exact closedMin _ _ ih (hF (n+1))

theorem inactive_gate (x beta active inactive : ℝ)
    (hb : 0 < beta) (ha : active ≤ x+beta)
    (hi : x+3*beta ≤ inactive) : min active inactive = active := by
  apply min_eq_left
  linarith

theorem interval_interpolation_strict (a b : ℝ) (h : a < b) :
    StrictMono (fun t : ℝ => (1-t)*a+t*b) := by
  intro x y hxy
  have hp := mul_pos (sub_pos.mpr hxy) (sub_pos.mpr h)
  nlinarith

#print axioms strict_min
#print axioms min_inverse_right
#print axioms minEquiv_strict
#print axioms minEquiv_inverse
#print axioms finiteMin_step
#print axioms finiteMin_coverage
#print axioms fiberEquiv_preserves
#print axioms fiberEquiv_roundtrip
#print axioms finite_lattice_membership
#print axioms inactive_gate
#print axioms interval_interpolation_strict
end P1144FiberOrder

namespace P1144MarkedCells

/-- Local injectivity plus incidence in actual shared preimages yields
global injectivity. H represents the already face-compatible glued map. -/
theorem glued_injective {I X Y : Type*}
    (C : I → Set X) (H : X → Y)
    (cover : ∀ x, ∃ i, x ∈ C i)
    (inj : ∀ i, Set.InjOn H (C i))
    (incidence : ∀ i j x y, x ∈ C i → y ∈ C j → H x = H y →
      ∃ z, z ∈ C i ∧ z ∈ C j ∧ H z = H x) :
    Function.Injective H := by
  intro x y hxy
  obtain ⟨i, hi⟩ := cover x
  obtain ⟨j, hj⟩ := cover y
  obtain ⟨z, hzi, hzj, hz⟩ := incidence i j x y hi hj hxy
  have hxz : x = z := inj i hi hzi hz.symm
  have hzy : z = y := inj j hzj hj (hz.trans hxy)
  exact hxz.trans hzy

theorem cell_observation_budget {X : Type*} [PseudoMetricSpace X]
    (a b c : X) (δ e : ℝ) (h1 : dist a b ≤ δ) (h2 : dist b c ≤ e) :
    dist a c ≤ δ+e :=
  (dist_triangle a b c).trans (add_le_add h1 h2)

#print axioms glued_injective
#print axioms cell_observation_budget
end P1144MarkedCells
