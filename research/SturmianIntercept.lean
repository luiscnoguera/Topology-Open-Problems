import Mathlib

namespace SturmianRecovery

noncomputable section

/-- Integer prefix counts place the intercept in a closed unit interval.
The strict integer threshold between two putative intercepts separates them. -/
theorem threshold_separates (p k : ℤ) (b t v : ℝ)
    (ht : (p : ℝ) ≤ t + b) (hv : v + b ≤ (p : ℝ) + 1)
    (h₁ : t + b < (k : ℝ)) (h₂ : (k : ℝ) < v + b) : False := by
  have hp : p < k := by exact_mod_cast (lt_of_le_of_lt ht h₁)
  have hq : k < p + 1 := by
    exact_mod_cast (lt_of_lt_of_le h₂ hv)
  omega

/-- The dense family of integer thresholds determines the intercept uniquely,
including both one-sided limits at the split rotation points. -/
theorem unique_intercept (a : ℝ) (P : ℕ → ℤ) (t v : ℝ)
    (ht : ∀ n, (P n : ℝ) ≤ t + n * a ∧ t + n * a ≤ (P n : ℝ) + 1)
    (hv : ∀ n, (P n : ℝ) ≤ v + n * a ∧ v + n * a ≤ (P n : ℝ) + 1)
    (hd : ∀ x y : ℝ, 0 ≤ x → y ≤ 1 → x < y →
      ∃ n : ℕ, ∃ k : ℤ, x + n * a < k ∧ (k : ℝ) < y + n * a)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    t = v := by
  rcases lt_trichotomy t v with h | h | h
  · obtain ⟨n,k,h₁,h₂⟩ := hd t v ht0 hv1 h
    exact False.elim (threshold_separates (P n) k (n*a) t v
      (ht n).1 (hv n).2 h₁ h₂)
  · exact h
  · obtain ⟨n,k,h₁,h₂⟩ := hd v t hv0 ht1 h
    exact False.elim (threshold_separates (P n) k (n*a) v t
      (hv n).1 (ht n).2 h₁ h₂)

/-- Roof values are a constant plus a continuous coboundary once the
intercept is recovered. -/
theorem roof_identity {X : Type*} (T : X → X) (tau b : X → ℝ)
    (a l0 l1 : ℝ) (h : ∀ x, b x = a + tau x - tau (T x)) (x : X) :
    l0 + (l1-l0)*b x =
      ((1-a)*l0+a*l1) + (-(l1-l0)*tau (T x)) - (-(l1-l0)*tau x) := by
  rw [h x]
  ring

def step {X : Type*} (T : X → X) (r : X → ℝ) (p : X × ℝ) : X × ℝ :=
  (T p.1,p.2-r p.1)

def vertical {X : Type*} (u : X → ℝ) (p : X × ℝ) : X × ℝ :=
  (p.1,p.2+u p.1)

def roofRel {X : Type*} (T : X → X) (r : X → ℝ) (p q : X × ℝ) : Prop :=
  q = step T r p

abbrev Suspension {X : Type*} (T : X → X) (r : X → ℝ) :=
  Quot (roofRel T r)

theorem vertical_step {X : Type*} (T : X → X) (r s u : X → ℝ)
    (h : ∀ x, r x = s x + u (T x) - u x) (p : X × ℝ) :
    vertical u (step T r p) = step T s (vertical u p) := by
  apply Prod.ext
  · rfl
  · change p.2 - r p.1 + u (T p.1) = p.2 + u p.1 - s p.1
    rw [h p.1]
    ring

def roofMap {X : Type*} (T : X → X) (r s u : X → ℝ)
    (h : ∀ x, r x = s x + u (T x) - u x) :
    Suspension T r → Suspension T s :=
  Quot.lift (fun p => Quot.mk (roofRel T s) (vertical u p)) (by
    intro p q hp
    apply Quot.sound
    change q = step T r p at hp
    change vertical u q = step T s (vertical u p)
    rw [hp,vertical_step T r s u h])

theorem reverse_identity {X : Type*} (T : X → X) (r s u : X → ℝ)
    (h : ∀ x, r x = s x + u (T x) - u x) :
    ∀ x, s x = r x + (-u) (T x) - (-u) x := by
  intro x
  change s x = r x + -u (T x) - -u x
  linarith [h x]

theorem roof_left_inverse {X : Type*} (T : X → X) (r s u : X → ℝ)
    (h : ∀ x, r x = s x + u (T x) - u x) :
    Function.LeftInverse (roofMap T s r (-u) (reverse_identity T r s u h))
      (roofMap T r s u h) := by
  intro z
  refine Quot.inductionOn z ?_
  intro p
  change Quot.mk (roofRel T r) (vertical (-u) (vertical u p)) = Quot.mk (roofRel T r) p
  apply congrArg (Quot.mk (roofRel T r))
  apply Prod.ext
  · rfl
  · change p.2 + u p.1 + -u p.1 = p.2
    ring

theorem roof_right_inverse {X : Type*} (T : X → X) (r s u : X → ℝ)
    (h : ∀ x, r x = s x + u (T x) - u x) :
    Function.RightInverse (roofMap T s r (-u) (reverse_identity T r s u h))
      (roofMap T r s u h) := by
  intro z
  refine Quot.inductionOn z ?_
  intro p
  change Quot.mk (roofRel T s) (vertical u (vertical (-u) p)) = Quot.mk (roofRel T s) p
  apply congrArg (Quot.mk (roofRel T s))
  apply Prod.ext
  · rfl
  · change p.2 + -u p.1 + u p.1 = p.2
    ring

theorem continuous_roofMap {X : Type*} [TopologicalSpace X] (T : X → X)
    (r s u : X → ℝ) (h : ∀ x, r x = s x + u (T x) - u x)
    (hu : Continuous u) : Continuous (roofMap T r s u h) := by
  apply continuous_quot_lift
  apply continuous_quot_mk.comp
  unfold vertical
  fun_prop

def roofHomeo {X : Type*} [TopologicalSpace X] (T : X → X)
    (r s u : X → ℝ) (h : ∀ x, r x = s x + u (T x) - u x)
    (hu : Continuous u) : Suspension T r ≃ₜ Suspension T s where
  toFun := roofMap T r s u h
  invFun := roofMap T s r (-u) (reverse_identity T r s u h)
  left_inv := roof_left_inverse T r s u h
  right_inv := roof_right_inverse T r s u h
  continuous_toFun := continuous_roofMap T r s u h hu
  continuous_invFun := continuous_roofMap T s r (-u) (reverse_identity T r s u h) hu.neg

def timeShift {X : Type*} (T : X → X) (r : X → ℝ) (v : ℝ) :
    Suspension T r → Suspension T r :=
  Quot.lift (fun p => Quot.mk (roofRel T r) (p.1,p.2+v)) (by
    intro p q hp
    apply Quot.sound
    change q = step T r p at hp
    subst q
    apply Prod.ext
    · rfl
    · change p.2-r p.1+v = p.2+v-r p.1
      ring)

theorem roof_conjugacy {X : Type*} [TopologicalSpace X] (T : X → X)
    (r s u : X → ℝ) (h : ∀ x, r x = s x + u (T x) - u x)
    (hu : Continuous u) (v : ℝ) (z : Suspension T r) :
    roofHomeo T r s u h hu (timeShift T r v z) =
      timeShift T s v (roofHomeo T r s u h hu z) := by
  refine Quot.inductionOn z ?_
  intro p
  change Quot.mk (roofRel T s) (vertical u (p.1,p.2+v)) =
    Quot.mk (roofRel T s) ((vertical u p).1,(vertical u p).2+v)
  apply congrArg (Quot.mk (roofRel T s))
  apply Prod.ext
  · rfl
  · change p.2+v+u p.1 = p.2+u p.1+v
    ring

end
end SturmianRecovery

#print axioms SturmianRecovery.threshold_separates
#print axioms SturmianRecovery.unique_intercept
#print axioms SturmianRecovery.roof_identity
#print axioms SturmianRecovery.roofHomeo
#print axioms SturmianRecovery.roof_conjugacy
