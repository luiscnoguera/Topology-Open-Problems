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
theorem positive_cone_transfer (C : ℝ) (_hC : 0 ≤ C) (T : KernelExtension A C)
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


namespace LipExtension
section SignedCone
variable {A : Type u} {X : Type v}

def posPart (f : A → ℝ) : A → ℝ := fun x => max (f x) 0

theorem pos_nonneg (f : A → ℝ) (x : A) : 0 ≤ posPart f x :=
  le_max_right _ _

theorem pos_difference (f : A → ℝ) (x : A) :
    posPart f x - posPart (-f) x = f x := by
  change max (f x) 0 - max (-f x) 0 = f x
  by_cases h : 0 ≤ f x
  · rw [max_eq_left h,max_eq_right (by linarith : -f x ≤ 0)]
    ring
  · have h' : f x ≤ 0 := le_of_not_ge h
    rw [max_eq_right h',max_eq_left (by linarith : 0 ≤ -f x)]
    ring

theorem pos_smul (c : ℝ) (hc : 0 ≤ c) (f : A → ℝ) :
    posPart (c • f) = c • posPart f := by
  funext x
  change max (c * f x) 0 = c * max (f x) 0
  by_cases h : 0 ≤ f x
  · rw [max_eq_left (mul_nonneg hc h),max_eq_left h]
  · have h' : f x ≤ 0 := le_of_not_ge h
    rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos hc h'),max_eq_right h',mul_zero]

def signedExtend (V : (A → ℝ) → X → ℝ) (f : A → ℝ) : X → ℝ :=
  V (posPart f) - V (posPart (-f))

theorem signed_add (V : (A → ℝ) → X → ℝ)
    (ha : ∀ f g, (∀ x, 0 ≤ f x) → (∀ x, 0 ≤ g x) →
      V (f+g) = V f + V g) (f g : A → ℝ) :
    signedExtend V (f+g) = signedExtend V f + signedExtend V g := by
  have he : posPart (f+g) + (posPart (-f) + posPart (-g)) =
      posPart (-(f+g)) + (posPart f + posPart g) := by
    funext x
    have h1 := pos_difference f x
    have h2 := pos_difference g x
    have h3 := pos_difference (f+g) x
    simp only [Pi.add_apply] at h3 ⊢
    linarith
  have hv := congrArg V he
  have hnon (p q : A → ℝ) (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) :
      ∀ x, 0 ≤ (p+q) x := fun x => add_nonneg (hp x) (hq x)
  rw [ha _ _ (pos_nonneg _) (hnon _ _ (pos_nonneg _) (pos_nonneg _)),
    ha _ _ (pos_nonneg _) (pos_nonneg _),
    ha _ _ (pos_nonneg _) (hnon _ _ (pos_nonneg _) (pos_nonneg _)),
    ha _ _ (pos_nonneg _) (pos_nonneg _)] at hv
  funext x
  have h := congrFun hv x
  simp only [Pi.add_apply] at h
  simp only [signedExtend,Pi.sub_apply,Pi.add_apply]
  linarith

theorem signed_smul (V : (A → ℝ) → X → ℝ)
    (hs : ∀ (c : ℝ) f, 0 ≤ c → (∀ x, 0 ≤ f x) → V (c • f) = c • V f)
    (c : ℝ) (f : A → ℝ) :
    signedExtend V (c • f) = c • signedExtend V f := by
  have hpos (c : ℝ) (hc : 0 ≤ c) (f : A → ℝ) :
      signedExtend V (c • f) = c • signedExtend V f := by
    have hn : -(c • f) = c • (-f) := by
      funext x
      simp
    rw [signedExtend,hn,pos_smul c hc f,pos_smul c hc (-f),
      hs _ _ hc (pos_nonneg _),hs _ _ hc (pos_nonneg _),signedExtend,smul_sub]
  by_cases hc : 0 ≤ c
  · exact hpos c hc f
  · have hneg : 0 ≤ -c := by linarith
    have he : c • f = -((-c) • f) := by
      funext x
      simp
    have hnegV (g : A → ℝ) : signedExtend V (-g) = -signedExtend V g := by
      simp [signedExtend,neg_sub]
    rw [he,hnegV,hpos _ hneg f,neg_smul,neg_neg]

end SignedCone

section SignedBound
variable {A : Type u} [MetricSpace A]

theorem pos_lipschitz (f : A → ℝ) (L : ℝ) (h : ScalarBound L f) :
    ScalarBound L (posPart f) := by
  intro x y
  have hh := abs_le.mp (h x y)
  change |max (f x) 0 - max (f y) 0| ≤ L*dist x y
  rw [abs_le]
  by_cases hx : 0 ≤ f x <;> by_cases hy : 0 ≤ f y
  · rw [max_eq_left hx,max_eq_left hy]
    exact hh
  · rw [max_eq_left hx,max_eq_right (le_of_not_ge hy)]
    constructor <;> linarith [le_of_not_ge hy]
  · rw [max_eq_right (le_of_not_ge hx),max_eq_left hy]
    constructor <;> linarith [le_of_not_ge hx]
  · rw [max_eq_right (le_of_not_ge hx),max_eq_right (le_of_not_ge hy)]
    constructor <;> linarith

end SignedBound

section ScalarExtension
variable {X : Type u} [MetricSpace X] (A : Set X)

/-- A full scalar linear extension obtained by group completion of the
positive cone, with distortion 4D/δ on bounded uniformly discrete domains.
The hypothesis is a kernel extension on the whole pseudometric cone. -/
theorem signed_cone_transfer (C : ℝ) (hC : 0 ≤ C) (T : KernelExtension A C)
    (a : A) (D δ : ℝ) (hD : 0 ≤ D) (hδ : 0 < δ)
    (hdiam : ∀ x y : A, dist x y ≤ D)
    (hsep : ∀ x y : A, x ≠ y → δ ≤ dist x y) :
    ∃ E : (A → ℝ) → X → ℝ,
      (∀ f x, E f x.val = f x) ∧
      (∀ f g, E (f+g) = E f + E g) ∧
      (∀ (c : ℝ) f, E (c • f) = c • E f) ∧
      (∀ f L, 0 ≤ L → ScalarBound L f → ScalarBound ((4*C*D/δ)*L) (E f)) := by
  obtain ⟨he,ha,hs,hb⟩ := positive_cone_transfer A C hC T a D δ hD hδ hdiam hsep
  let V := positiveExtend A T a
  let center (f : A → ℝ) : A → ℝ := fun x => f x - f a
  let E (f : A → ℝ) : X → ℝ := signedExtend V (center f) + fun _ => f a
  have hcenter (f : A → ℝ) : center f a = 0 := by simp [center]
  have hposzero (f : A → ℝ) : posPart (center f) a = 0 := by
    simp [posPart,hcenter]
  have hnegzero (f : A → ℝ) : posPart (-(center f)) a = 0 := by
    simp [posPart,hcenter]
  refine ⟨E,?_,?_,?_,?_⟩
  · intro f x
    change V (posPart (center f)) x.val - V (posPart (-(center f))) x.val + f a = f x
    dsimp only [V]
    rw [he _ (pos_nonneg _) (hposzero f) x,he _ (pos_nonneg _) (hnegzero f) x,
      pos_difference]
    dsimp [center]
    ring
  · intro f g
    have hc : center (f+g) = center f + center g := by
      funext x
      simp [center]
      ring
    funext x
    change signedExtend V (center (f+g)) x + (f+g) a =
      signedExtend V (center f) x + f a + (signedExtend V (center g) x + g a)
    rw [hc,signed_add V ha]
    simp only [Pi.add_apply]
    ring
  · intro c f
    have hc : center (c • f) = c • center f := by
      funext x
      simp [center,mul_sub]
    funext x
    change signedExtend V (center (c • f)) x + c*f a =
      c*(signedExtend V (center f) x + f a)
    rw [hc,signed_smul V hs]
    simp [mul_add]
  · intro f L hL hf
    have hc : ScalarBound L (center f) := by
      intro x y
      change |(f x-f a)-(f y-f a)| ≤ _
      convert hf x y using 1 <;> ring
    have hn : ScalarBound L (-(center f)) := by
      intro x y
      change |-center f x - -center f y| ≤ _
      rw [show -center f x - -center f y = -(center f x-center f y) by ring,abs_neg]
      exact hc x y
    have h1 := hb _ L hL (pos_nonneg _) (hposzero f) (pos_lipschitz _ L hc)
    have h2 := hb _ L hL (pos_nonneg _) (hnegzero f) (pos_lipschitz _ L hn)
    intro x y
    have h1' := abs_le.mp (h1 x y)
    have h2' := abs_le.mp (h2 x y)
    change |(V (posPart (center f)) x - V (posPart (-(center f))) x + f a) -
      (V (posPart (center f)) y - V (posPart (-(center f))) y + f a)| ≤ _
    rw [show (4*C*D/δ)*L = C*(2*L*D/δ)+C*(2*L*D/δ) by ring,add_mul,abs_le]
    constructor <;> linarith

end ScalarExtension
#print axioms signed_add
#print axioms signed_smul
#print axioms signed_cone_transfer
end LipExtension
