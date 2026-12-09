import Mathlib

/-! The three-terminal cut cone gives a lossless transfer from scalar
extensions to pseudometric extensions. No claim of the converse. -/
namespace ThreeTerminal
set_option autoImplicit false
set_option warningAsError true
universe u
abbrev A := Fin 3
def Pseudo {Y : Type u} (p : Y → Y → ℝ) : Prop :=
  (∀ x y, 0 ≤ p x y) ∧ (∀ x, p x x = 0) ∧
  (∀ x y, p x y = p y x) ∧ (∀ x y z, p x z ≤ p x y + p y z)

noncomputable def w (p : A → A → ℝ) (i : A) : ℝ :=
  if i=0 then (p 0 1+p 0 2-p 1 2)/2
  else if i=1 then (p 0 1+p 1 2-p 0 2)/2
  else (p 0 2+p 1 2-p 0 1)/2

theorem weight_nonneg (p : A → A → ℝ) (hp : Pseudo p) (i : A) : 0 ≤ w p i := by
  obtain ⟨_,_,hs,ht⟩ := hp
  fin_cases i <;> norm_num [w,Fin.ext_iff,Fin.coe_ofNat_eq_mod]
  · linarith [ht 1 0 2,hs 1 0]
  · linarith [ht 0 1 2]
  · linarith [ht 0 2 1,hs 2 1]

set_option linter.unusedTactic false in
theorem weight_pair (p : A → A → ℝ) (hp : Pseudo p) (i j : A) (h : i ≠ j) :
    w p i+w p j=p i j := by
  obtain ⟨_,_,hs,_⟩ := hp
  fin_cases i <;> fin_cases j <;> norm_num [w,Fin.ext_iff,Fin.coe_ofNat_eq_mod] at h ⊢
  all_goals
    (try rw [hs 1 0]); (try rw [hs 2 0]); (try rw [hs 2 1]); ring <;> first | rfl | exact hs _ _

section Transfer
variable {X : Type u} [MetricSpace X] (e : A → X)

def indicator (i : A) (j : A) : ℝ := if j=i then 1 else 0

structure ScalarExt (C : ℝ) where
  op : (A → ℝ) → X → ℝ
  add : ∀ f g, op (f+g)=op f+op g
  smul : ∀ (c : ℝ) f, op (c • f)=c • op f
  restrict : ∀ f i, op f (e i)=f i
  bound : ∀ f L, 0 ≤ L → (∀ i j, |f i-f j| ≤ L*dist (e i) (e j)) →
    ∀ x y, |op f x-op f y| ≤ C*L*dist x y

structure KernelExt (C : ℝ) where
  op : (A → A → ℝ) → X → X → ℝ
  pseudo : ∀ p, Pseudo p → Pseudo (op p)
  add : ∀ p q, Pseudo p → Pseudo q → op (p+q)=op p+op q
  smul : ∀ (c : ℝ) p, 0 ≤ c → Pseudo p → op (c • p)=c • op p
  restrict : ∀ p, Pseudo p → ∀ i j, op p (e i) (e j)=p i j
  bound : ∀ p L, Pseudo p → 0 ≤ L → (∀ i j, p i j ≤ L*dist (e i) (e j)) →
    ∀ x y, op p x y ≤ C*L*dist x y

variable {e} {C : ℝ}

def mu (E : ScalarExt e C) (x : X) (i : A) : ℝ := E.op (indicator i) x

theorem expand (E : ScalarExt e C) (f : A → ℝ) (x : X) :
    E.op f x = f 0*mu E x 0+f 1*mu E x 1+f 2*mu E x 2 := by
  have he : f = (f 0 • indicator 0 + f 1 • indicator 1) + f 2 • indicator 2 := by
    funext i
    fin_cases i <;> norm_num [indicator,Fin.ext_iff,Fin.coe_ofNat_eq_mod]; rfl
  calc
    E.op f x = E.op ((f 0 • indicator 0 + f 1 • indicator 1) + f 2 • indicator 2) x :=
      congrArg (fun g => E.op g x) he
    _ = _ := by simp only [E.add,E.smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mu]

noncomputable def Q (E : ScalarExt e C) (p : A → A → ℝ) (x y : X) : ℝ :=
  w p 0*|mu E x 0-mu E y 0|+
  w p 1*|mu E x 1-mu E y 1|+
  w p 2*|mu E x 2-mu E y 2|

theorem Q_pseudo (E : ScalarExt e C) (p : A → A → ℝ) (hp : Pseudo p) :
    Pseudo (Q E p) := by
  have h0 := weight_nonneg p hp 0
  have h1 := weight_nonneg p hp 1
  have h2 := weight_nonneg p hp 2
  refine ⟨?_,?_,?_,?_⟩
  · intro x y
    unfold Q
    positivity
  · intro x
    simp [Q]
  · intro x y
    unfold Q
    rw [abs_sub_comm (mu E x 0),abs_sub_comm (mu E x 1),abs_sub_comm (mu E x 2)]
  · intro x y z
    have h (i : A) : |mu E x i-mu E z i| ≤
        |mu E x i-mu E y i|+|mu E y i-mu E z i| := by
      rw [show mu E x i-mu E z i = (mu E x i-mu E y i)+(mu E y i-mu E z i) by ring]
      exact abs_add_le _ _
    have ha := mul_le_mul_of_nonneg_left (h 0) h0
    have hb := mul_le_mul_of_nonneg_left (h 1) h1
    have hc := mul_le_mul_of_nonneg_left (h 2) h2
    unfold Q
    linarith

theorem Q_add (E : ScalarExt e C) (p q : A → A → ℝ) : Q E (p+q)=Q E p+Q E q := by
  funext x y
  simp only [Q,w,Pi.add_apply,if_pos rfl]
  norm_num [Fin.ext_iff,Fin.coe_ofNat_eq_mod]
  ring

theorem Q_smul (E : ScalarExt e C) (c : ℝ) (p : A → A → ℝ) :
    Q E (c • p)=c • Q E p := by
  funext x y
  simp only [Q,w,Pi.smul_apply,smul_eq_mul,if_pos rfl]
  norm_num [Fin.ext_iff,Fin.coe_ofNat_eq_mod]
  ring

theorem Q_restrict (E : ScalarExt e C) (p : A → A → ℝ) (hp : Pseudo p) (i j : A) :
    Q E p (e i) (e j)=p i j := by
  have he (i k : A) : mu E (e i) k=indicator k i := E.restrict _ _
  fin_cases i <;> fin_cases j <;>
    norm_num [Q,he,indicator,Fin.ext_iff,Fin.coe_ofNat_eq_mod]
  all_goals first
    | exact (hp.2.1 _).symm
    | (apply weight_pair p hp; decide)
    | (rw [add_comm]; apply weight_pair p hp; decide)

theorem Q_bound (E : ScalarExt e C) (p : A → A → ℝ) (hp : Pseudo p)
    (L : ℝ) (hL : 0 ≤ L) (h : ∀ i j, p i j ≤ L*dist (e i) (e j))
    (x y : X) : Q E p x y ≤ C*L*dist x y := by
  let f : A → ℝ := fun i =>
    if 0 ≤ mu E x i-mu E y i then w p i else -w p i
  have hf (i : A) : |f i| ≤ w p i := by
    have hn := weight_nonneg p hp i
    dsimp [f]
    split <;> simp [abs_of_nonneg hn]
  have hLip (i j : A) : |f i-f j| ≤ L*dist (e i) (e j) := by
    by_cases hij : i=j
    · subst j
      simp [hL]
    · calc
        |f i-f j| ≤ |f i|+|f j| := by
          simpa only [sub_zero,zero_sub,abs_neg] using abs_sub_le (f i) 0 (f j)
        _ ≤ w p i+w p j := add_le_add (hf i) (hf j)
        _ = p i j := weight_pair p hp i j hij
        _ ≤ _ := h i j
  have hfprod (i : A) : f i*(mu E x i-mu E y i)=w p i*|mu E x i-mu E y i| := by
    dsimp [f]
    split
    · rw [abs_of_nonneg (by assumption)]
    · rw [abs_of_nonpos (le_of_not_ge (by assumption))]
      ring
  have heq : E.op f x-E.op f y=Q E p x y := by
    rw [expand E f x,expand E f y]
    unfold Q
    rw [← hfprod 0,← hfprod 1,← hfprod 2]
    ring
  calc
    Q E p x y = E.op f x-E.op f y := heq.symm
    _ ≤ |E.op f x-E.op f y| := le_abs_self _
    _ ≤ _ := E.bound f L hL hLip x y

/-- For three terminals, every scalar operator yields a pseudometric
operator with exactly the same bound, by a positive cut decomposition. -/
noncomputable def transfer (E : ScalarExt e C) : KernelExt e C where
  op := Q E
  pseudo := Q_pseudo E
  add := fun p q _ _ => Q_add E p q
  smul := fun c p _ _ => Q_smul E c p
  restrict := Q_restrict E
  bound := fun p L hp hL h => Q_bound E p hp L hL h

theorem three_terminal_comparison : Nonempty (ScalarExt e C) → Nonempty (KernelExt e C) :=
  fun ⟨E⟩ => ⟨transfer E⟩

end Transfer
#print axioms weight_pair
#print axioms Q_bound
#print axioms three_terminal_comparison
end ThreeTerminal
