import Mathlib

/-! A cut basis with controlled scalar coefficients transfers a
pseudometric extension certificate to a scalar one, without loss
for exact weighted tree path metrics. -/
namespace StretchCutBasis
set_option autoImplicit false
set_option warningAsError true
universe u v w
variable {A : Type u} {X : Type v} [MetricSpace X] {I : Type w} [Fintype I]

def Pseudo {Y : Type*} (p : Y → Y → ℝ) : Prop :=
  (∀ x y, 0 ≤ p x y) ∧ (∀ x, p x x=0) ∧
  (∀ x y, p x y=p y x) ∧ (∀ x y z, p x z ≤ p x y+p y z)

def cut (b : A → ℝ) (x y : A) : ℝ := |b x-b y|

theorem cut_pseudo (b : A → ℝ) : Pseudo (cut b) := by
  refine ⟨fun _ _ => abs_nonneg _,fun x => by simp [cut],fun _ _ => abs_sub_comm _ _,?_⟩
  intro x y z
  exact abs_sub_le _ _ _

theorem pseudo_add {p q : A → A → ℝ} (hp : Pseudo p) (hq : Pseudo q) : Pseudo (p+q) := by
  obtain ⟨hp1,hp2,hp3,hp4⟩ := hp
  obtain ⟨hq1,hq2,hq3,hq4⟩ := hq
  refine ⟨fun x y => add_nonneg (hp1 x y) (hq1 x y), ?_, ?_, ?_⟩
  · intro x
    simp [Pi.add_apply,hp2,hq2]
  · intro x y
    simp only [Pi.add_apply,hp3 x y,hq3 x y]
  · intro x y z
    simp only [Pi.add_apply]
    linarith [hp4 x y z,hq4 x y z]

theorem pseudo_smul {p : A → A → ℝ} (hp : Pseudo p) (r : ℝ) (hr : 0 ≤ r) :
    Pseudo (r • p) := by
  obtain ⟨h1,h2,h3,h4⟩ := hp
  refine ⟨fun x y => mul_nonneg hr (h1 x y),?_,?_,?_⟩
  · intro x
    simp [Pi.smul_apply,h2]
  · intro x y
    simp only [Pi.smul_apply,h3 x y]
  · intro x y z
    simp only [Pi.smul_apply,smul_eq_mul,← mul_add]
    exact mul_le_mul_of_nonneg_left (h4 x y z) hr

theorem pseudo_zero : Pseudo (0 : A → A → ℝ) := by
  simp [Pseudo]

omit [Fintype I] in
theorem pseudo_sum (s : Finset I) (p : I → A → A → ℝ) (hp : ∀ i, Pseudo (p i)) :
    Pseudo (∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (pseudo_zero (A := A))
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact pseudo_add (hp i) ih

structure Kernel (e : A → X) (C : ℝ) where
  op : (A → A → ℝ) → X → X → ℝ
  pseudo : ∀ p, Pseudo p → Pseudo (op p)
  add : ∀ p q, Pseudo p → Pseudo q → op (p+q)=op p+op q
  smul : ∀ (r : ℝ) p, 0 ≤ r → Pseudo p → op (r • p)=r • op p
  restrict : ∀ p, Pseudo p → ∀ x y, op p (e x) (e y)=p x y
  bound : ∀ p L, Pseudo p → 0 ≤ L →
    (∀ x y, p x y ≤ L*dist (e x) (e y)) →
    ∀ x y, op p x y ≤ C*L*dist x y

variable {e : A → X} {C : ℝ}

omit [Fintype I] in
theorem map_sum (T : Kernel e C) (s : Finset I) (p : I → A → A → ℝ)
    (hp : ∀ i, Pseudo (p i)) : T.op (∑ i ∈ s, p i)=∑ i ∈ s, T.op (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h := T.smul 0 0 le_rfl (pseudo_zero (A := A))
    simpa using h
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,T.add _ _ (hp i) (pseudo_sum s p hp),ih]

/-- Cut-coordinate basis: scalar coefficients are differences along
chosen edges, with a weighted cut metric dominating their cost. -/
structure Certificate (e : A → X) (I : Type w) [Fintype I] where
  root : A
  b : I → A → ℝ
  nonneg : ∀ i x, 0 ≤ b i x
  rootzero : ∀ i, b i root=0
  l : I → ℝ
  lnonneg : ∀ i, 0 ≤ l i
  u : I → A
  v : I → A
  edge : ∀ i, dist (e (v i)) (e (u i)) ≤ l i
  expand : ∀ (f : A → ℝ) x, f x=f root+∑ i, (f (v i)-f (u i))*b i x
  stretch : ℝ
  stretch_nonneg : 0 ≤ stretch
  budget : ∀ x y, (∑ i, l i*cut (b i) x y) ≤ stretch*dist (e x) (e y)

structure Scalar (e : A → X) (C : ℝ) where
  op : (A → ℝ) → X → ℝ
  add : ∀ f g, op (f+g)=op f+op g
  smul : ∀ (r : ℝ) f, op (r • f)=r • op f
  restrict : ∀ f x, op f (e x)=f x
  bound : ∀ f L, 0 ≤ L → (∀ x y, |f x-f y| ≤ L*dist (e x) (e y)) →
    ∀ x y, |op f x-op f y| ≤ C*L*dist x y

def coeff (B : Certificate e I) (f : A → ℝ) (i : I) : ℝ :=
  f (B.v i)-f (B.u i)

def g (T : Kernel e C) (B : Certificate e I) (i : I) (x : X) : ℝ :=
  T.op (cut (B.b i)) x (e B.root)

noncomputable def E (T : Kernel e C) (B : Certificate e I) (f : A → ℝ) (x : X) : ℝ :=
  f B.root+∑ i, coeff B f i*g T B i x

theorem weighted_budget (T : Kernel e C) (B : Certificate e I) (x y : X) :
    (∑ i, B.l i*T.op (cut (B.b i)) x y) ≤ (C*B.stretch)*dist x y := by
  let p : I → A → A → ℝ := fun i => B.l i • cut (B.b i)
  have hp (i : I) : Pseudo (p i) := pseudo_smul (cut_pseudo (B.b i)) _ (B.lnonneg i)
  have hsum := map_sum T Finset.univ p hp
  have hb := T.bound (∑ i, p i) B.stretch (pseudo_sum Finset.univ p hp) B.stretch_nonneg
    (fun a b => by simpa only [p,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,one_mul] using B.budget a b) x y
  rw [hsum] at hb
  simp only [Finset.sum_apply,p,T.smul _ _ (B.lnonneg _) (cut_pseudo _),Pi.smul_apply,smul_eq_mul,mul_one] at hb
  exact hb

theorem E_bound (T : Kernel e C) (B : Certificate e I) (f : A → ℝ) (L : ℝ)
    (hL : 0 ≤ L) (hf : ∀ a b, |f a-f b| ≤ L*dist (e a) (e b)) (x y : X) :
    |E T B f x-E T B f y| ≤ (C*B.stretch)*L*dist x y := by
  have hcoeff (i : I) : |coeff B f i| ≤ L*B.l i :=
    (hf _ _).trans (mul_le_mul_of_nonneg_left (B.edge i) hL)
  have hg (i : I) : |g T B i x-g T B i y| ≤ T.op (cut (B.b i)) x y := by
    obtain ⟨_,_,hs,ht⟩ := T.pseudo _ (cut_pseudo (B.b i))
    unfold g
    rw [abs_le]
    have h1 := ht x y (e B.root)
    have h2 := ht y x (e B.root)
    rw [hs y x] at h2
    constructor <;> linarith
  have hn (i : I) : 0 ≤ T.op (cut (B.b i)) x y := (T.pseudo _ (cut_pseudo _)).1 x y
  have he : E T B f x-E T B f y=∑ i, coeff B f i*(g T B i x-g T B i y) := by
    unfold E
    simp only [mul_sub,Finset.sum_sub_distrib]
    ring
  rw [he]
  calc
    |∑ i, coeff B f i*(g T B i x-g T B i y)| ≤
        ∑ i, |coeff B f i*(g T B i x-g T B i y)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, L*(B.l i*T.op (cut (B.b i)) x y) := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      calc
        _ ≤ |coeff B f i| * T.op (cut (B.b i)) x y :=
          mul_le_mul_of_nonneg_left (hg i) (abs_nonneg _)
        _ ≤ (L*B.l i)*T.op (cut (B.b i)) x y :=
          mul_le_mul_of_nonneg_right (hcoeff i) (hn i)
        _ = _ := by ring
    _ = L*∑ i, B.l i*T.op (cut (B.b i)) x y := by rw [Finset.mul_sum]
    _ ≤ L*((C*B.stretch)*dist x y) := mul_le_mul_of_nonneg_left (weighted_budget T B x y) hL
    _ = _ := by ring

noncomputable def transfer (T : Kernel e C) (B : Certificate e I) : Scalar e (C*B.stretch) where
  op := E T B
  add := by
    intro f h
    funext x
    simp only [E,coeff,Pi.add_apply]
    simp_rw [show ∀ a b c d t : ℝ, (a+b-(c+d))*t=(a-c)*t+(b-d)*t by intros; ring,
      Finset.sum_add_distrib]
    ring
  smul := by
    intro r f
    funext x
    simp only [E,coeff,Pi.smul_apply,smul_eq_mul]
    simp_rw [← mul_sub, mul_assoc,← Finset.mul_sum]
    ring
  restrict := by
    intro f x
    unfold E g coeff
    simp only [T.restrict _ (cut_pseudo _),cut,B.rootzero,sub_zero,abs_of_nonneg (B.nonneg _ _)]
    exact (B.expand f x).symm
  bound := E_bound T B

theorem cut_basis_comparison (B : Certificate e I) :
    Nonempty (Kernel e C) → Nonempty (Scalar e (C*B.stretch)) :=
  fun ⟨T⟩ => ⟨transfer T B⟩

#print axioms weighted_budget
#print axioms E_bound
#print axioms cut_basis_comparison
end StretchCutBasis
