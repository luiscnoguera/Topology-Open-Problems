import Mathlib

/-! P1009–P1010: transfer certificates for Lipschitz extension operators.
No claim of a solution of the general comparison question. -/
namespace LipExtension
set_option autoImplicit false
set_option warningAsError true
universe u v

def Pseudo {A : Type u} (p : A → A → ℝ) : Prop :=
  (∀ x y, 0 ≤ p x y) ∧ (∀ x, p x x = 0) ∧
  (∀ x y, p x y = p y x) ∧ (∀ x y z, p x z ≤ p x y + p y z)

def KernelBound {A : Type u} [MetricSpace A] (C : ℝ) (p : A → A → ℝ) : Prop :=
  ∀ x y, p x y ≤ C * dist x y

def ScalarBound {A : Type u} [MetricSpace A] (C : ℝ) (f : A → ℝ) : Prop :=
  ∀ x y, |f x - f y| ≤ C * dist x y

section Retracts
variable {X : Type u} [MetricSpace X] (A : Set X)

def pullKernel (r : X → A) (p : A → A → ℝ) : X → X → ℝ :=
  fun x y => p (r x) (r y)

def pullScalar (r : X → A) (f : A → ℝ) : X → ℝ := f ∘ r

theorem retract_extension (r : X → A) (L : ℝ)
    (hr : ∀ x : A, r x.val = x)
    (hLip : ∀ x y, dist (r x) (r y) ≤ L * dist x y) :
    (∀ p, Pseudo p → Pseudo (pullKernel A r p)) ∧
    (∀ p C, 0 ≤ C → KernelBound C p → KernelBound (C*L) (pullKernel A r p)) ∧
    (∀ p x y, pullKernel A r p x.val y.val = p x y) ∧
    (∀ p q, pullKernel A r (p+q) = pullKernel A r p + pullKernel A r q) ∧
    (∀ (c : ℝ) p, pullKernel A r (c • p) = c • pullKernel A r p) ∧
    (∀ f C, 0 ≤ C → ScalarBound C f → ScalarBound (C*L) (pullScalar A r f)) ∧
    (∀ f x, pullScalar A r f x.val = f x) ∧
    (∀ f g, pullScalar A r (f+g) = pullScalar A r f + pullScalar A r g) ∧
    (∀ (c : ℝ) f, pullScalar A r (c • f) = c • pullScalar A r f) := by
  refine ⟨?_, ?_, ?_, fun _ _ => rfl, fun _ _ => rfl, ?_, ?_, fun _ _ => rfl, fun _ _ => rfl⟩
  · rintro p ⟨hn,hz,hs,ht⟩
    exact ⟨fun x y => hn (r x) (r y), fun x => hz (r x),
      fun x y => hs (r x) (r y), fun x y z => ht (r x) (r y) (r z)⟩
  · intro p C hC hp x y
    change p (r x) (r y) ≤ (C*L)*dist x y
    rw [mul_assoc]
    exact (hp (r x) (r y)).trans (mul_le_mul_of_nonneg_left (hLip x y) hC)
  · intro p x y
    simp [pullKernel,hr]
  · intro f C hC hf x y
    change |f (r x) - f (r y)| ≤ (C*L)*dist x y
    rw [mul_assoc]
    exact (hf (r x) (r y)).trans (mul_le_mul_of_nonneg_left (hLip x y) hC)
  · intro f x
    simp [pullScalar,hr]

end Retracts

section Cone
variable {A : Type u}

noncomputable def star (f : A → ℝ) (x y : A) : ℝ := by
  classical
  exact if x = y then 0 else f x + f y

theorem star_pseudo (f : A → ℝ) (hf : ∀ x, 0 ≤ f x) : Pseudo (star f) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y
    by_cases h : x = y
    · simp [star,h]
    · simp [star,h,hf,add_nonneg]
  · intro x
    simp [star]
  · intro x y
    by_cases h : x = y
    · subst y
      rfl
    · simp [star,h,Ne.symm h,add_comm]
  · intro x y z
    by_cases hxz : x = z
    · subst z
      simp only [star,if_pos rfl]
      by_cases h : x = y
      · simp [h]
      · simp [h,Ne.symm h]
        linarith [hf x,hf y]
    · by_cases hxy : x = y
      · subst y
        simp [star,hxz]
      · by_cases hyz : y = z
        · subst z
          simp [star,hxy]
        · simp only [star,if_neg hxz,if_neg hxy,if_neg hyz]
          linarith [hf y]

theorem star_add (f g : A → ℝ) : star (f+g) = star f + star g := by
  classical
  funext x y
  by_cases h : x = y
  · simp [star,h]
  · simp [star,h]
    ring

theorem star_smul (f : A → ℝ) (c : ℝ) : star (c • f) = c • star f := by
  classical
  funext x y
  by_cases h : x = y
  · simp [star,h]
  · simp [star,h,mul_add]

theorem star_anchor (f : A → ℝ) (a : A) (ha : f a = 0) (x : A) :
    star f x a = f x := by
  classical
  by_cases h : x = a
  · subst x
    simp [star,ha]
  · simp [star,h,ha]

end Cone

section Bound
variable {A : Type u} [MetricSpace A]

/-- Bounded uniformly discrete domains admit a norm-controlled linear
embedding of the positive scalar cone into the pseudometric cone. -/
theorem star_bound (a : A) (f : A → ℝ) (L D δ : ℝ)
    (hL : 0 ≤ L) (hD : 0 ≤ D) (hδ : 0 < δ)
    (hf : ∀ x, 0 ≤ f x) (ha : f a = 0)
    (hLip : ScalarBound L f)
    (hdiam : ∀ x y : A, dist x y ≤ D)
    (hsep : ∀ x y : A, x ≠ y → δ ≤ dist x y) :
    KernelBound (2*L*D/δ) (star f) := by
  classical
  have hval (x : A) : f x ≤ L*D := by
    have h := hLip x a
    rw [ha,sub_zero,abs_of_nonneg (hf x)] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hdiam x a) hL)
  intro x y
  by_cases h : x = y
  · subst y
    simp [star]
  · rw [star]
    simp only [if_neg h]
    have hC : 0 ≤ 2*L*D/δ := by positivity
    have hmul := mul_le_mul_of_nonneg_left (hsep x y h) hC
    have he : (2*L*D/δ)*δ = 2*L*D := div_mul_cancel₀ _ (ne_of_gt hδ)
    rw [he] at hmul
    linarith [hval x,hval y]

end Bound

section Transfer
variable {X : Type u} [MetricSpace X] (A : Set X)

structure KernelExtension (C : ℝ) where
  op : (A → A → ℝ) → (X → X → ℝ)
  pseudo : ∀ p, Pseudo p → Pseudo (op p)
  add : ∀ p q, Pseudo p → Pseudo q → op (p+q) = op p + op q
  smul : ∀ (c : ℝ) p, 0 ≤ c → Pseudo p → op (c • p) = c • op p
  restrict : ∀ p, Pseudo p → ∀ x y : A, op p x.val y.val = p x y
  bound : ∀ p L, Pseudo p → 0 ≤ L → KernelBound L p → KernelBound (C*L) (op p)

noncomputable def positiveExtend {C : ℝ} (T : KernelExtension A C) (a : A) (f : A → ℝ) : X → ℝ :=
  fun x => T.op (star f) x a.val

/-- Transfer from a pseudometric extension to a scalar positive-cone
extension, with the explicit distortion factor 2D/δ. -/
theorem positive_cone_transfer (C : ℝ) (hC : 0 ≤ C) (T : KernelExtension A C)
    (a : A) (D δ : ℝ) (hD : 0 ≤ D) (hδ : 0 < δ)
    (hdiam : ∀ x y : A, dist x y ≤ D)
    (hsep : ∀ x y : A, x ≠ y → δ ≤ dist x y) :
    (∀ f, (∀ x, 0 ≤ f x) → f a = 0 → ∀ x : A, positiveExtend A T a f x.val = f x) ∧
    (∀ f g, (∀ x, 0 ≤ f x) → (∀ x, 0 ≤ g x) →
      positiveExtend A T a (f+g) = positiveExtend A T a f + positiveExtend A T a g) ∧
    (∀ (c : ℝ) f, 0 ≤ c → (∀ x, 0 ≤ f x) →
      positiveExtend A T a (c • f) = c • positiveExtend A T a f) ∧
    (∀ f L, 0 ≤ L → (∀ x, 0 ≤ f x) → f a = 0 → ScalarBound L f →
      ScalarBound (C*(2*L*D/δ)) (positiveExtend A T a f)) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro f hf ha x
    rw [positiveExtend,T.restrict _ (star_pseudo f hf),star_anchor f a ha x]
  · intro f g hf hg
    funext x
    simp only [positiveExtend,star_add,T.add _ _ (star_pseudo f hf) (star_pseudo g hg),Pi.add_apply]
  · intro c f hc hf
    funext x
    simp only [positiveExtend,star_smul,T.smul _ _ hc (star_pseudo f hf),Pi.smul_apply]
  · intro f L hL hf ha hLip x y
    have hp := star_pseudo f hf
    obtain ⟨hn,hz,hs,ht⟩ := T.pseudo _ hp
    have hb := T.bound _ _ hp (by positivity : 0 ≤ 2*L*D/δ)
      (star_bound a f L D δ hL hD hδ hf ha hLip hdiam hsep)
    change |T.op (star f) x a.val - T.op (star f) y a.val| ≤ _
    rw [abs_le]
    have hxy := ht x y a.val
    have hyx := ht y x a.val
    rw [hs y x] at hyx
    have h := hb x y
    constructor <;> linarith

end Transfer
#print axioms retract_extension
#print axioms star_pseudo
#print axioms star_bound
#print axioms positive_cone_transfer
end LipExtension
