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
      convert hf x y using 1; ring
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


namespace LipExtension
section OrderedPerturbation
variable {A : Type u} [LinearOrder A] [MetricSpace A]

def oriented (f : A → ℝ) (x y : A) : ℝ :=
  if x ≤ y then f y - f x else f x - f y

omit [MetricSpace A] in
theorem oriented_symm (f : A → ℝ) (x y : A) : oriented f x y = oriented f y x := by
  rcases lt_trichotomy x y with h | h | h
  · simp [oriented,h.le,not_le_of_gt h]
  · subst y
    rfl
  · simp [oriented,h.le,not_le_of_gt h]

omit [MetricSpace A] in
theorem oriented_add (f g : A → ℝ) : oriented (f+g) = oriented f + oriented g := by
  funext x y
  by_cases h : x ≤ y
  · simp only [oriented,if_pos h,Pi.add_apply]
    ring
  · simp only [oriented,if_neg h,Pi.add_apply]
    ring

omit [MetricSpace A] in
theorem oriented_smul (c : ℝ) (f : A → ℝ) : oriented (c • f) = c • oriented f := by
  funext x y
  by_cases h : x ≤ y
  · simp only [oriented,if_pos h,Pi.smul_apply,smul_eq_mul]
    ring
  · simp only [oriented,if_neg h,Pi.smul_apply,smul_eq_mul]
    ring

theorem oriented_bound (f : A → ℝ) (L : ℝ) (hf : ScalarBound L f) (x y : A) :
    |oriented f x y| ≤ L * dist x y := by
  by_cases h : x ≤ y
  · rw [oriented,if_pos h,abs_sub_comm]
    exact hf x y
  · rw [oriented,if_neg h]
    exact hf x y

def IntervalMetric (A : Type u) [LinearOrder A] [MetricSpace A] : Prop :=
  ∀ x y z : A, x ≤ y → y ≤ z →
    dist x y ≤ dist x z ∧ dist y z ≤ dist x z

def perturb (L : ℝ) (f : A → ℝ) (x y : A) : ℝ :=
  2*L*dist x y + oriented f x y

theorem perturb_add (L M : ℝ) (f g : A → ℝ) :
    perturb (L+M) (f+g) = perturb L f + perturb M g := by
  funext x y
  simp only [perturb,oriented_add,Pi.add_apply]
  ring

theorem perturb_smul (L c : ℝ) (f : A → ℝ) :
    perturb (c*L) (c • f) = c • perturb L f := by
  funext x y
  simp only [perturb,oriented_smul,Pi.smul_apply,smul_eq_mul]
  ring

theorem perturb_zero (L : ℝ) (x y : A) :
    perturb L (0 : A → ℝ) x y = 2*L*dist x y := by
  simp [perturb,oriented]

theorem perturb_pseudo (hord : IntervalMetric A) (L : ℝ) (hL : 0 ≤ L)
    (f : A → ℝ) (hf : ScalarBound L f) :
    Pseudo (perturb L f) ∧ KernelBound (3*L) (perturb L f) := by
  have hsym (x y : A) : perturb L f x y = perturb L f y x := by
    rw [perturb,perturb,dist_comm x y,oriented_symm f x y]
  have habs (x y : A) := abs_le.mp (oriented_bound f L hf x y)
  have hsorted (x y z : A) (hxy : x ≤ y) (hyz : y ≤ z) :
      perturb L f x z ≤ perturb L f x y + perturb L f y z ∧
      perturb L f x y ≤ perturb L f x z + perturb L f y z ∧
      perturb L f y z ≤ perturb L f x y + perturb L f x z := by
    have hchain : oriented f x z = oriented f x y + oriented f y z := by
      simp only [oriented,if_pos hxy,if_pos hyz,if_pos (hxy.trans hyz)]
      ring
    obtain ⟨h1,h2⟩ := hord x y z hxy hyz
    have hc : 0 ≤ 2*L := by positivity
    have h3 := mul_le_mul_of_nonneg_left (dist_triangle x y z) hc
    have h4 := mul_le_mul_of_nonneg_left h1 hc
    have h5 := mul_le_mul_of_nonneg_left h2 hc
    have h6 := (habs x y).1
    have h7 := (habs y z).1
    dsimp [perturb]
    constructor
    · linarith
    · constructor <;> linarith
  refine ⟨⟨?_,?_,hsym,?_⟩,?_⟩
  · intro x y
    have h := (habs x y).1
    have h' := mul_nonneg hL (dist_nonneg (x := x) (y := y))
    dsimp [perturb]
    linarith
  · intro x
    simp [perturb,oriented]
  · intro x y z
    rcases le_total x y with hxy | hyx
    · rcases le_total y z with hyz | hzy
      · exact (hsorted x y z hxy hyz).1
      · rcases le_total x z with hxz | hzx
        · have h := (hsorted x z y hxz hzy).2.1
          linarith [hsym z y]
        · have h := (hsorted z x y hzx hxy).2.1
          linarith [hsym z x,hsym z y,hsym y z]
    · rcases le_total x z with hxz | hzx
      · have h := (hsorted y x z hyx hxz).2.2
        linarith [hsym y x]
      · rcases le_total y z with hyz | hzy
        · have h := (hsorted y z x hyz hzx).2.2
          linarith [hsym z x,hsym y x]
        · have h := (hsorted z y x hzy hyx).1
          linarith [hsym z x,hsym z y,hsym y x]
  · intro x y
    have h := (habs x y).2
    dsimp [perturb]
    linarith

end OrderedPerturbation

section OrderedExtension
variable {X : Type u} [MetricSpace X] (A : Set X)

def Admissible (p : A → A → ℝ) : Prop :=
  Pseudo p ∧ ∃ L : ℝ, 0 ≤ L ∧ KernelBound L p

def ScalarAdmissible (f : A → ℝ) : Prop :=
  ∃ L : ℝ, 0 ≤ L ∧ ScalarBound L f

structure LipKernelExtension (C : ℝ) where
  op : (A → A → ℝ) → X → X → ℝ
  pseudo : ∀ p, Admissible A p → Pseudo (op p)
  add : ∀ p q, Admissible A p → Admissible A q → op (p+q) = op p + op q
  smul : ∀ (c : ℝ) p, 0 ≤ c → Admissible A p → op (c • p) = c • op p
  restrict : ∀ p, Admissible A p → ∀ x y : A, op p x.val y.val = p x y
  bound : ∀ p L, Admissible A p → 0 ≤ L → KernelBound L p → KernelBound (C*L) (op p)

variable [LinearOrder A] {C : ℝ}

theorem perturb_admissible (hord : IntervalMetric A) (L : ℝ) (hL : 0 ≤ L)
    (f : A → ℝ) (hf : ScalarBound L f) :
    Admissible A (perturb L f) := by
  obtain ⟨hp,hb⟩ := perturb_pseudo hord L hL f hf
  exact ⟨hp,3*L,by positivity,hb⟩

omit [LinearOrder A] in
theorem scalar_zero_bound (L : ℝ) (hL : 0 ≤ L) : ScalarBound L (0 : A → ℝ) := by
  intro x y
  simp only [Pi.zero_apply,sub_self,abs_zero]
  exact mul_nonneg hL dist_nonneg

omit [LinearOrder A] in
theorem scalar_neg_bound (f : A → ℝ) (L : ℝ) (hf : ScalarBound L f) :
    ScalarBound L (-f) := by
  intro x y
  change |-f x - -f y| ≤ _
  rw [show -f x - -f y = -(f x-f y) by ring,abs_neg]
  exact hf x y

omit [LinearOrder A] in
theorem scalar_add_bound (f g : A → ℝ) (L M : ℝ)
    (hf : ScalarBound L f) (hg : ScalarBound M g) : ScalarBound (L+M) (f+g) := by
  intro x y
  change |f x+g x-(f y+g y)| ≤ _
  rw [show f x+g x-(f y+g y) = (f x-f y)+(g x-g y) by ring,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hf x y) (hg x y))

omit [LinearOrder A] in
theorem scalar_smul_bound (f : A → ℝ) (L c : ℝ) (hc : 0 ≤ c)
    (hf : ScalarBound L f) : ScalarBound (c*L) (c • f) := by
  intro x y
  change |c*f x-c*f y| ≤ _
  rw [← mul_sub,abs_mul,abs_of_nonneg hc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf x y) hc

def paramExtend (T : LipKernelExtension A C) (a : A) (f : A → ℝ) (L : ℝ)
    (x : X) : ℝ :=
  T.op (perturb L f) x a.val - T.op (perturb L 0) x a.val + f a

theorem param_independent (T : LipKernelExtension A C) (hord : IntervalMetric A)
    (a : A) (f : A → ℝ) (L M : ℝ) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hf : ScalarBound L f) (hf' : ScalarBound M f) :
    paramExtend A T a f L = paramExtend A T a f M := by
  have hEq : perturb L f + perturb M (0 : A → ℝ) =
      perturb M f + perturb L (0 : A → ℝ) := by
    funext x y
    simp only [Pi.add_apply,perturb_zero]
    dsimp [perturb]
    ring
  have h := congrArg T.op hEq
  rw [T.add _ _ (perturb_admissible A hord L hL f hf)
      (perturb_admissible A hord M hM 0 (scalar_zero_bound A M hM)),
      T.add _ _ (perturb_admissible A hord M hM f hf')
      (perturb_admissible A hord L hL 0 (scalar_zero_bound A L hL))] at h
  funext x
  have hx := congrFun (congrFun h x) a.val
  simp only [Pi.add_apply] at hx
  dsimp [paramExtend]
  linarith

theorem param_add (T : LipKernelExtension A C) (hord : IntervalMetric A)
    (a : A) (f g : A → ℝ) (L M : ℝ) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hf : ScalarBound L f) (hg : ScalarBound M g) :
    paramExtend A T a (f+g) (L+M) =
      paramExtend A T a f L + paramExtend A T a g M := by
  have hzero : perturb (L+M) (0 : A → ℝ) = perturb L 0 + perturb M 0 := by
    simpa only [add_zero] using perturb_add L M (0 : A → ℝ) 0
  funext x
  simp only [paramExtend,perturb_add,hzero,
    T.add _ _ (perturb_admissible A hord L hL f hf)
      (perturb_admissible A hord M hM g hg),
    T.add _ _ (perturb_admissible A hord L hL 0 (scalar_zero_bound A L hL))
      (perturb_admissible A hord M hM 0 (scalar_zero_bound A M hM)),Pi.add_apply]
  ring

theorem param_smul (T : LipKernelExtension A C) (hord : IntervalMetric A)
    (a : A) (f : A → ℝ) (L c : ℝ) (hL : 0 ≤ L) (hc : 0 ≤ c)
    (hf : ScalarBound L f) :
    paramExtend A T a (c • f) (c*L) = c • paramExtend A T a f L := by
  have hzero : perturb (c*L) (0 : A → ℝ) = c • perturb L 0 := by
    simpa only [smul_zero] using perturb_smul L c (0 : A → ℝ)
  funext x
  simp only [paramExtend,perturb_smul,hzero,
    T.smul _ _ hc (perturb_admissible A hord L hL f hf),
    T.smul _ _ hc (perturb_admissible A hord L hL 0 (scalar_zero_bound A L hL)),
    Pi.smul_apply,smul_eq_mul]
  ring

theorem param_bound (T : LipKernelExtension A C) (hord : IntervalMetric A)
    (a : A) (f : A → ℝ) (L : ℝ) (hL : 0 ≤ L) (hf : ScalarBound L f) :
    ScalarBound (2*C*L) (paramExtend A T a f L) := by
  let p := perturb L f
  let q := perturb L (-f)
  let b := perturb L (0 : A → ℝ)
  have hp := perturb_admissible A hord L hL f hf
  have hq := perturb_admissible A hord L hL (-f) (scalar_neg_bound A f L hf)
  have hb := perturb_admissible A hord L hL 0 (scalar_zero_bound A L hL)
  have he : p+q = b+b := by
    dsimp [p,q,b]
    rw [← perturb_add,← perturb_add,add_neg_cancel,add_zero]
  have hs := congrArg T.op he
  rw [T.add _ _ hp hq,T.add _ _ hb hb] at hs
  have hbase : KernelBound (2*L) b := by
    intro x y
    exact le_of_eq (perturb_zero L x y)
  have hbound := T.bound b (2*L) hb (by positivity) hbase
  obtain ⟨_,_,hpSym,hpTri⟩ := T.pseudo p hp
  obtain ⟨_,_,hqSym,hqTri⟩ := T.pseudo q hq
  intro x y
  have hx := congrFun (congrFun hs x) a.val
  have hy := congrFun (congrFun hs y) a.val
  have hxy := congrFun (congrFun hs x) y
  simp only [Pi.add_apply] at hx hy hxy
  have hp1 := hpTri x y a.val
  have hp2 := hpTri y x a.val
  rw [hpSym y x] at hp2
  have hq1 := hqTri x y a.val
  have hq2 := hqTri y x a.val
  rw [hqSym y x] at hq2
  have hB := hbound x y
  change |(T.op p x a.val - T.op b x a.val + f a) -
    (T.op p y a.val - T.op b y a.val + f a)| ≤ _
  rw [abs_le]
  have hmul : 2*C*L*dist x y = (C*(2*L))*dist x y := by ring
  rw [hmul]
  constructor <;> linarith

/-- The bound does not depend on the aspect ratio. The linearity assumptions
on T are needed only on Lipschitz pseudometrics. -/
theorem ordered_metric_transfer (T : LipKernelExtension A C) (hord : IntervalMetric A)
    (a : A) (ha : ∀ x : A, a ≤ x) :
    ∃ E : (A → ℝ) → X → ℝ,
      (∀ f, ScalarAdmissible A f → ∀ x : A, E f x.val = f x) ∧
      (∀ f g, ScalarAdmissible A f → ScalarAdmissible A g →
        E (f+g) = E f + E g) ∧
      (∀ (c : ℝ) f, ScalarAdmissible A f → E (c • f) = c • E f) ∧
      (∀ f L, 0 ≤ L → ScalarBound L f → ScalarBound (2*C*L) (E f)) := by
  classical
  let E (f : A → ℝ) : X → ℝ :=
    if h : ScalarAdmissible A f then paramExtend A T a f (Classical.choose h) else 0
  have hE (f : A → ℝ) (L : ℝ) (hL : 0 ≤ L) (hf : ScalarBound L f) :
      E f = paramExtend A T a f L := by
    have h : ScalarAdmissible A f := ⟨L,hL,hf⟩
    dsimp [E]
    rw [dif_pos h]
    exact param_independent A T hord a f _ L
      (Classical.choose_spec h).1 hL (Classical.choose_spec h).2 hf
  have hAdd (f g : A → ℝ) (hf : ScalarAdmissible A f) (hg : ScalarAdmissible A g) :
      E (f+g) = E f + E g := by
    obtain ⟨L,hL,hf⟩ := hf
    obtain ⟨M,hM,hg⟩ := hg
    rw [hE _ _ (add_nonneg hL hM) (scalar_add_bound A f g L M hf hg),
      hE f L hL hf,hE g M hM hg]
    exact param_add A T hord a f g L M hL hM hf hg
  have hSmul (c : ℝ) (hc : 0 ≤ c) (f : A → ℝ) (hf : ScalarAdmissible A f) :
      E (c • f) = c • E f := by
    obtain ⟨L,hL,hf⟩ := hf
    rw [hE _ _ (mul_nonneg hc hL) (scalar_smul_bound A f L c hc hf),hE f L hL hf]
    exact param_smul A T hord a f L c hL hc hf
  have hzero : E (0 : A → ℝ) = 0 := by
    rw [hE _ 0 le_rfl (scalar_zero_bound A 0 le_rfl)]
    funext x
    simp [paramExtend]
  have hNeg (f : A → ℝ) (hf : ScalarAdmissible A f) : E (-f) = -E f := by
    have hn : ScalarAdmissible A (-f) := by
      obtain ⟨L,hL,hf⟩ := hf
      exact ⟨L,hL,scalar_neg_bound A f L hf⟩
    have h := hAdd f (-f) hf hn
    rw [add_neg_cancel,hzero] at h
    funext x
    have hx := congrFun h x
    simp only [Pi.zero_apply,Pi.add_apply,Pi.neg_apply] at hx ⊢
    linarith
  refine ⟨E,?_,hAdd,?_,?_⟩
  · rintro f ⟨L,hL,hf⟩ x
    rw [hE f L hL hf]
    dsimp [paramExtend]
    rw [T.restrict _ (perturb_admissible A hord L hL f hf),
      T.restrict _ (perturb_admissible A hord L hL 0 (scalar_zero_bound A L hL)),
      perturb_zero,perturb,oriented]
    by_cases h : x ≤ a
    · have he : x = a := le_antisymm h (ha x)
      subst x
      simp
    · simp only [if_neg h]
      ring
  · intro c f hf
    by_cases hc : 0 ≤ c
    · exact hSmul c hc f hf
    · have hc' : 0 ≤ -c := by linarith
      have hn : ScalarAdmissible A ((-c) • f) := by
        obtain ⟨L,hL,hf⟩ := hf
        exact ⟨(-c)*L,mul_nonneg hc' hL,scalar_smul_bound A f L (-c) hc' hf⟩
      have he : c • f = -((-c) • f) := by funext x; simp
      rw [he,hNeg _ hn,hSmul (-c) hc' f hf,neg_smul,neg_neg]
  · intro f L hL hf
    rw [hE f L hL hf]
    exact param_bound A T hord a f L hL hf

end OrderedExtension
#print axioms perturb_pseudo
#print axioms param_bound
#print axioms ordered_metric_transfer
end LipExtension
