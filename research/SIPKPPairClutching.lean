import Mathlib

/-! The endpoint identities for parameterized pair maps on mapping tori.
The quotient construction, pair topology and radial extension are written
in the companion manuscript. -/

namespace SIPKPPairClutching

variable {X Y T : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The clutching condition is equivalent to equality of the relative
endpoint maps after normalizing by the initial marking. -/
theorem normalized_clutch (source : X ≃ₜ X) (target : Y ≃ₜ Y)
    (first last : X ≃ₜ Y) :
    (∀ x, target (last x) = first (source x)) ↔
    (∀ x, first.symm (last x) = first.symm (target.symm (first (source x)))) := by
  constructor
  · intro h x
    apply congrArg first.symm
    apply target.injective
    simpa only [Homeomorph.apply_symm_apply] using h x
  · intro h x
    have he := first.symm.injective (h x)
    simpa only [Homeomorph.apply_symm_apply] using congrArg target he

/-- A forward seam identity also identifies the seam for the inverse.
This is the gluing check needed to obtain a homeomorphism of pairs. -/
theorem inverse_clutch (source : X ≃ₜ X) (target : Y ≃ₜ Y)
    (first last : X ≃ₜ Y)
    (h : ∀ x, target (last x) = first (source x)) :
    ∀ y, source (last.symm y) = first.symm (target y) := by
  intro y
  have he := congrArg first.symm (h (last.symm y))
  simpa only [Homeomorph.apply_symm_apply, Homeomorph.symm_apply_apply] using he.symm

/-- A continuously parameterized marking takes the designated pair to the
designated pair in both directions, so its complement is retained. -/
theorem complement_iff (mark : T → X ≃ₜ Y) (A : T → Set X) (B : T → Set Y)
    (pair : ∀ t, mark t '' A t = B t) (t : T) (x : X) :
    mark t x ∉ B t ↔ x ∉ A t := by
  rw [← pair t]
  constructor
  · intro h hx
    exact h ⟨x,hx,rfl⟩
  · rintro h ⟨y,hy,he⟩
    exact h ((mark t).injective he ▸ hy)

/-- The quotient by the seam identifications of a cut cylinder. -/
inductive Seam {A I : Type*} (h : A ≃ A) (start stop : I) :
    I × A → I × A → Prop
  | glue (x : A) : Seam h start stop (stop,x) (start,h x)

/-- Compatible markings induce inverse maps on the actual seam quotients.
Topology on these quotients is handled by the written descent argument. -/
def seamQuotientEquiv {A B I : Type*} (start stop : I) (source : A ≃ A) (target : B ≃ B)
    (mark : I → A ≃ B) (h : ∀ x, target (mark stop x) = mark start (source x)) :
    Quot (Seam source start stop) ≃ Quot (Seam target start stop) where
  toFun := Quot.lift (fun p => Quot.mk (Seam target start stop) (p.1,mark p.1 p.2)) (by
    intro x y he
    cases he with
    | glue x =>
      apply Quot.sound
      change Seam target start stop (stop,mark stop x) (start,mark start (source x))
      rw [← h x]
      exact Seam.glue _)
  invFun := Quot.lift (fun p => Quot.mk (Seam source start stop) (p.1,(mark p.1).symm p.2)) (by
    intro x y he
    cases he with
    | glue y =>
      apply Quot.sound
      change Seam source start stop (stop,(mark stop).symm y)
        (start,(mark start).symm (target y))
      have hh := congrArg (mark start).symm (h ((mark stop).symm y))
      simp only [Equiv.apply_symm_apply,Equiv.symm_apply_apply] at hh
      rw [hh]
      exact Seam.glue _)
  left_inv := by
    intro z
    induction z using Quot.inductionOn with
    | _ p =>
      change Quot.mk _ (p.1,(mark p.1).symm (mark p.1 p.2)) = Quot.mk _ p
      rw [Equiv.symm_apply_apply]
  right_inv := by
    intro z
    induction z using Quot.inductionOn with
    | _ p =>
      change Quot.mk _ (p.1,mark p.1 ((mark p.1).symm p.2)) = Quot.mk _ p
      rw [Equiv.apply_symm_apply]

#print axioms seamQuotientEquiv
#print axioms normalized_clutch
#print axioms inverse_clutch
#print axioms complement_iff
end SIPKPPairClutching

/-! Quantitative kernels for collapsing monodromy and the fixed-cut test.
The tube geometry, Whitney regularity and complement group computations
remain written in Ch49-SIPKP-collapsing-monodromy.md. -/
namespace SIPKPCollapsingMonodromy

/-- Uniform shrinking budgets for radial position and unit-tangent errors. -/
theorem shrinking_budget (C r δ : ℝ) (hC : 0 ≤ C)
    (hr0 : 0 ≤ r) (hr : r ≤ δ) :
    C * r ≤ C * δ ∧ C * r ^ 2 ≤ C * δ ^ 2 := by
  have hδ : 0 ≤ δ := hr0.trans hr
  have hsq : r ^ 2 ≤ δ ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hr) (add_nonneg hδ hr0)]
  exact ⟨mul_le_mul_of_nonneg_left hr hC, mul_le_mul_of_nonneg_left hsq hC⟩

/-- Absolute shrinking need not decrease a normalized relative error. -/
theorem relative_ratio (r d g : ℝ) (hr : 0 < r) (hd : 0 < d) :
    (r ^ 2 * g) / (r ^ 2 * d) = g / d := by
  have hne : r ^ 2 * d ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (ne_of_gt hr)) (ne_of_gt hd)
  apply (div_eq_div_iff hne (ne_of_gt hd)).2
  ring

/-- The fixed-cut separation condition excludes collisions of marked
points under simultaneous small displacements. -/
theorem separated_cut {E : Type*} [PseudoMetricSpace E]
    (a b x y : E) (ε : ℝ) (h : 2 * ε < dist a b)
    (hx : dist a x ≤ ε) (hy : dist b y ≤ ε) : x ≠ y := by
  intro he
  subst y
  have ht := dist_triangle a x b
  rw [dist_comm x b] at ht
  linarith

/-- The complement obstruction is invariant under any group isomorphism,
even if the ambient pair map forgets the bundle projection. -/
theorem nontrivial_center_map {G H : Type*} [Group G] [Group H]
    (e : G ≃* H)
    (h : ∃ z : G, z ≠ 1 ∧ ∀ x : G, z * x = x * z) :
    ∃ z : H, z ≠ 1 ∧ ∀ x : H, z * x = x * z := by
  obtain ⟨z,hz,hcomm⟩ := h
  refine ⟨e z,?_,?_⟩
  · intro he
    apply hz
    apply e.injective
    simpa only [map_one] using he
  · intro y
    obtain ⟨x,rfl⟩ := e.surjective y
    simpa only [map_mul] using congrArg e (hcomm x)

theorem nontrivial_center_iff {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) :
    (∃ z : G, z ≠ 1 ∧ ∀ x : G, z * x = x * z) ↔
    (∃ z : H, z ≠ 1 ∧ ∀ x : H, z * x = x * z) :=
  ⟨nontrivial_center_map e, nontrivial_center_map e.symm⟩

#print axioms shrinking_budget
#print axioms relative_ratio
#print axioms separated_cut
#print axioms nontrivial_center_map
#print axioms nontrivial_center_iff
end SIPKPCollapsingMonodromy

/-! Scalar radial and relative collar kernels for localized SIPKP.
The controlled ambient-pair transport is a written argument. -/
namespace SIPKPLocalized

theorem radial_margin (a b ε : ℝ)
    (ha : 1/2 ≤ a) (herr : |b-a| ≤ 5*ε)
    (he : ε < 1/20) : 1/4 < b := by
  have hl := neg_le_of_abs_le herr
  linarith

theorem radial_interpolation (r R t : ℝ)
    (hr : r ≤ R) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    r ≤ (1-t)*R+t*r ∧ (1-t)*R+t*r ≤ R := by
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr hr)]
  · nlinarith [mul_nonneg ht (sub_nonneg.mpr hr)]

theorem collar_stationary {A : Type*} (P Q : ℝ → A ≃ A)
    (r R t r0 : ℝ) (hr : r ≤ R) (hr0 : r0 ≤ r)
    (ht : 0 ≤ t) (ht' : t ≤ 1)
    (same : ∀ s, r0 ≤ s → s ≤ R → P s = Q s) (x : A) :
    Q ((1-t)*R+t*r) ((P ((1-t)*R+t*r)).symm x) = x := by
  obtain ⟨hlo,hhi⟩ := radial_interpolation r R t hr ht ht'
  rw [← same _ (hr0.trans hlo) hhi]
  exact Equiv.apply_symm_apply _ _

#print axioms radial_margin
#print axioms radial_interpolation
#print axioms collar_stationary
end SIPKPLocalized
