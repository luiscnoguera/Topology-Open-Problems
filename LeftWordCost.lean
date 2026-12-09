import Mathlib

/-! P1008: the order of free-word cancellations permits a linear
cost construction without imposing conjugacy invariance.
This file checks the local reduction and concatenation certificates;
continuity in the free topological group is a separate question. -/
namespace LeftWordCost
set_option autoImplicit false
set_option warningAsError true
universe u
variable {A : Type u}
abbrev Letter (A : Type u) := A × Bool

structure StarData (A : Type u) where
  d : A → A → ℝ
  s : A → ℝ
  dz : ∀ a, d a a = 0
  dn : ∀ a b, 0 ≤ d a b
  ds : ∀ a b, d a b = d b a
  dt : ∀ a b c, d a c ≤ d a b+d b c
  sn : ∀ a, 0 ≤ s a
  st : ∀ a b, s a ≤ d a b+s b
  cap : ∀ a b, d a b ≤ s a+s b

def adjust (d : A → A → ℝ) (s : A → ℝ) : Option (Letter A) → Letter A → ℝ
  | some (a,false), (b,true) => d a b-s a-s b
  | _, _ => 0

def costFrom (d : A → A → ℝ) (s : A → ℝ) (prev : Option (Letter A)) :
    List (Letter A) → ℝ
  | [] => 0
  | a::l => s a.1+adjust d s prev a+costFrom d s (some a) l

def cost (d : A → A → ℝ) (s : A → ℝ) (l : List (Letter A)) : ℝ :=
  costFrom d s none l

theorem adjust_nonpos (D : StarData A) (prev : Option (Letter A)) (a : Letter A) :
    adjust D.d D.s prev a ≤ 0 := by
  rcases a with ⟨a,b⟩
  cases prev with
  | none => simp [adjust]
  | some p =>
    rcases p with ⟨x,c⟩
    cases b <;> cases c <;> simp [adjust]; linarith [D.cap x a]

theorem start_le (D : StarData A) (prev : Option (Letter A)) (l : List (Letter A)) :
    costFrom D.d D.s prev l ≤ cost D.d D.s l := by
  cases l with
  | nil => simp [cost,costFrom]
  | cons a l =>
    change D.s a.1 + adjust D.d D.s prev a + costFrom D.d D.s (some a) l ≤ D.s a.1 + 0 + costFrom D.d D.s (some a) l
    linarith [adjust_nonpos D prev a]

theorem cost_append_from (D : StarData A) (prev : Option (Letter A))
    (l m : List (Letter A)) :
    costFrom D.d D.s prev (l++m) ≤ costFrom D.d D.s prev l+cost D.d D.s m := by
  induction l generalizing prev with
  | nil => simpa [costFrom] using start_le D prev m
  | cons a l ih =>
    simp only [List.cons_append,costFrom]
    linarith [ih (some a)]

theorem cost_append (D : StarData A) (l m : List (Letter A)) :
    cost D.d D.s (l++m) ≤ cost D.d D.s l+cost D.d D.s m :=
  cost_append_from D none l m

/-- Cancel an adjacent inverse pair, taking both neighboring signs
into account. The two-sided case is exactly the original triangle
inequality; a one-sided case uses the star radius inequality. -/
theorem cancel_head (D : StarData A) (prev : Option (Letter A))
    (a : A) (b : Bool) (l : List (Letter A)) :
    costFrom D.d D.s prev l ≤
      costFrom D.d D.s prev ((a,b)::(a,!b)::l) := by
  cases prev with
  | none =>
    cases l with
    | nil =>
      cases b <;> simp [costFrom,adjust,D.dz]; linarith [D.sn a]
    | cons q l =>
      rcases q with ⟨y,c⟩
      cases b <;> cases c <;>
        simp only [costFrom,adjust,Bool.not_false,Bool.not_true,Prod.fst,D.dz] <;>
        linarith [D.sn a,D.st y a,D.st a y,D.cap a y,D.ds a y]
  | some p =>
    rcases p with ⟨x,c⟩
    cases l with
    | nil =>
      cases b <;> cases c <;>
        simp only [costFrom,adjust,Bool.not_false,Bool.not_true,Prod.fst,D.dz] <;>
        linarith [D.sn a,D.st x a,D.st a x,D.cap x a,D.ds x a]
    | cons q l =>
      rcases q with ⟨y,e⟩
      cases b <;> cases c <;> cases e <;>
        simp only [costFrom,adjust,Bool.not_false,Bool.not_true,Prod.fst,D.dz] <;>
        linarith [D.sn a,D.st x a,D.st y a,D.st a x,D.st a y,
          D.cap x y,D.cap x a,D.cap a y,D.ds a x,D.ds a y,D.dt x a y]

theorem cancel_inside (D : StarData A) (prev : Option (Letter A))
    (l m : List (Letter A)) (a : A) (b : Bool) :
    costFrom D.d D.s prev (l++m) ≤
      costFrom D.d D.s prev (l++(a,b)::(a,!b)::m) := by
  induction l generalizing prev with
  | nil => exact cancel_head D prev a b m
  | cons q l ih =>
    simp only [List.cons_append,costFrom]
    linarith [ih (some q)]

theorem reduction_step (D : StarData A) {l m : List (Letter A)}
    (h : FreeGroup.Red.Step l m) : cost D.d D.s m ≤ cost D.d D.s l := by
  cases h with
  | @not l m a b => exact cancel_inside D none l m a b

theorem reduction_cost (D : StarData A) {l m : List (Letter A)}
    (h : FreeGroup.Red l m) : cost D.d D.s m ≤ cost D.d D.s l := by
  induction h with
  | refl => exact le_rfl
  | tail _ hs ih => exact (reduction_step D hs).trans ih

theorem adjust_add (d e : A → A → ℝ) (s t : A → ℝ)
    (p : Option (Letter A)) (a : Letter A) :
    adjust (d+e) (s+t) p a = adjust d s p a+adjust e t p a := by
  rcases a with ⟨a,b⟩
  cases p with
  | none => simp [adjust]
  | some p =>
    rcases p with ⟨x,c⟩
    cases b <;> cases c <;> simp [adjust,Pi.add_apply]; ring

theorem cost_add_from (d e : A → A → ℝ) (s t : A → ℝ)
    (p : Option (Letter A)) (l : List (Letter A)) :
    costFrom (d+e) (s+t) p l = costFrom d s p l+costFrom e t p l := by
  induction l generalizing p with
  | nil => simp [costFrom]
  | cons a l ih =>
    simp only [costFrom,adjust_add,Pi.add_apply,ih]
    ring

theorem cost_add (d e : A → A → ℝ) (s t : A → ℝ) (l : List (Letter A)) :
    cost (d+e) (s+t) l=cost d s l+cost e t l :=
  cost_add_from d e s t none l

theorem adjust_smul (r : ℝ) (d : A → A → ℝ) (s : A → ℝ)
    (p : Option (Letter A)) (a : Letter A) :
    adjust (r • d) (r • s) p a = r*adjust d s p a := by
  rcases a with ⟨a,b⟩
  cases p with
  | none => simp [adjust]
  | some p =>
    rcases p with ⟨x,c⟩
    cases b <;> cases c <;> simp [adjust,Pi.smul_apply,smul_eq_mul]; ring

theorem cost_smul_from (r : ℝ) (d : A → A → ℝ) (s : A → ℝ)
    (p : Option (Letter A)) (l : List (Letter A)) :
    costFrom (r • d) (r • s) p l = r*costFrom d s p l := by
  induction l generalizing p with
  | nil => simp [costFrom]
  | cons a l ih =>
    simp only [costFrom,adjust_smul,Pi.smul_apply,smul_eq_mul,ih]
    ring

theorem cost_smul (r : ℝ) (d : A → A → ℝ) (s : A → ℝ) (l : List (Letter A)) :
    cost (r • d) (r • s) l=r*cost d s l :=
  cost_smul_from r d s none l

section Group
variable [DecidableEq A]

def length (d : A → A → ℝ) (s : A → ℝ) (g : FreeGroup A) : ℝ :=
  cost d s g.toWord

theorem length_subadd (D : StarData A) (x y : FreeGroup A) :
    length D.d D.s (x*y) ≤ length D.d D.s x+length D.d D.s y := by
  have h : x*y=FreeGroup.mk (x.toWord++y.toWord) := by
    rw [← FreeGroup.mul_mk,FreeGroup.mk_toWord,FreeGroup.mk_toWord]
  unfold length
  rw [h,FreeGroup.toWord_mk]
  exact (reduction_cost D FreeGroup.reduce.red).trans (cost_append D _ _)

theorem length_add (d e : A → A → ℝ) (s t : A → ℝ) (g : FreeGroup A) :
    length (d+e) (s+t) g=length d s g+length e t g :=
  cost_add d e s t g.toWord

theorem length_smul (r : ℝ) (d : A → A → ℝ) (s : A → ℝ) (g : FreeGroup A) :
    length (r • d) (r • s) g=r*length d s g :=
  cost_smul r d s g.toWord

end Group
#print axioms cancel_head
#print axioms reduction_cost
#print axioms length_subadd
#print axioms length_add
end LeftWordCost
