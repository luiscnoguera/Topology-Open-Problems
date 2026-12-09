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


namespace LeftWordCost
section Complete
variable {A : Type u}

def flip (a : Letter A) : Letter A := (a.1,!a.2)

def endState (prev : Option (Letter A)) : List (Letter A) → Option (Letter A)
  | [] => prev
  | a::l => endState (some a) l

theorem endState_snoc (prev : Option (Letter A)) (l : List (Letter A)) (a : Letter A) :
    endState prev (l++[a]) = some a := by
  induction l generalizing prev with
  | nil => rfl
  | cons b l ih => exact ih (some b)

theorem cost_snoc_from (d : A → A → ℝ) (s : A → ℝ)
    (prev : Option (Letter A)) (l : List (Letter A)) (a : Letter A) :
    costFrom d s prev (l++[a]) =
      costFrom d s prev l+s a.1+adjust d s (endState prev l) a := by
  induction l generalizing prev with
  | nil => simp [costFrom,endState]
  | cons b l ih =>
    simp only [List.cons_append,costFrom,endState,ih]
    ring

theorem cost_snoc (d : A → A → ℝ) (s : A → ℝ) (l : List (Letter A)) (a : Letter A) :
    cost d s (l++[a]) = cost d s l+s a.1+adjust d s (endState none l) a :=
  cost_snoc_from d s none l a

theorem cost_cons_pair (d : A → A → ℝ) (s : A → ℝ) (a b : Letter A)
    (l : List (Letter A)) :
    cost d s (a::b::l) = s a.1+cost d s (b::l)+adjust d s (some a) b := by
  simp only [cost,costFrom,adjust]
  ring

theorem adjust_flip (D : StarData A) (a b : Letter A) :
    adjust D.d D.s (some (flip b)) (flip a) = adjust D.d D.s (some a) b := by
  rcases a with ⟨a,i⟩
  rcases b with ⟨b,j⟩
  cases i <;> cases j <;> simp [flip,adjust,D.ds b a]
  ring

theorem invRev_single (a : Letter A) : FreeGroup.invRev [a] = [flip a] := by
  rfl

theorem cost_invRev (D : StarData A) (l : List (Letter A)) :
    cost D.d D.s (FreeGroup.invRev l) = cost D.d D.s l := by
  induction l with
  | nil => simp [FreeGroup.invRev,cost,costFrom]
  | cons a l ih =>
    rw [FreeGroup.invRev_cons,invRev_single,cost_snoc,ih]
    cases l with
    | nil => simp [FreeGroup.invRev,endState,cost,costFrom,adjust,flip]
    | cons b l =>
      have he : endState none (FreeGroup.invRev (b::l)) = some (flip b) := by
        rw [FreeGroup.invRev_cons,invRev_single,endState_snoc]
      rw [he,adjust_flip D a b,cost_cons_pair]
      change cost D.d D.s (b::l)+D.s a.1+adjust D.d D.s (some a) b =
        D.s a.1+cost D.d D.s (b::l)+adjust D.d D.s (some a) b
      ring

theorem pair_cost (D : StarData A) (a b : A) (l : List (Letter A)) :
    cost D.d D.s ((a,false)::(b,true)::l) = D.d a b+cost D.d D.s l := by
  cases l with
  | nil => simp [cost,costFrom,adjust]
  | cons q l =>
    rcases q with ⟨c,j⟩
    cases j <;> simp [cost,costFrom,adjust] <;> ring

theorem cost_nonneg (D : StarData A) (l : List (Letter A)) : 0 ≤ cost D.d D.s l := by
  cases l with
  | nil => simp [cost,costFrom]
  | cons a l =>
    rcases a with ⟨a,i⟩
    cases l with
    | nil => simpa [cost,costFrom,adjust] using D.sn a
    | cons b l =>
      rcases b with ⟨b,j⟩
      by_cases h : i=false ∧ j=true
      · obtain ⟨rfl,rfl⟩ := h
        rw [pair_cost]
        exact add_nonneg (D.dn a b) (cost_nonneg D l)
      · rw [cost_cons_pair]
        have ha : adjust D.d D.s (some (a,i)) (b,j)=0 := by
          cases i <;> cases j <;> simp_all [adjust]
        rw [ha,add_zero]
        exact add_nonneg (D.sn a) (cost_nonneg D ((b,j)::l))
termination_by l.length

section Group
variable [DecidableEq A]

theorem length_inv (D : StarData A) (g : FreeGroup A) :
    length D.d D.s g⁻¹=length D.d D.s g := by
  unfold length
  rw [FreeGroup.toWord_inv,cost_invRev D]

theorem length_zero (D : StarData A) : length D.d D.s (1 : FreeGroup A)=0 := by
  simp [length,FreeGroup.toWord_one,cost,costFrom]

theorem length_pos (D : StarData A) (hd : ∀ a b, a ≠ b → 0 < D.d a b)
    (hs : ∀ a, 0 < D.s a) (g : FreeGroup A) (hg : g ≠ 1) :
    0 < length D.d D.s g := by
  unfold length
  cases hw : g.toWord with
  | nil => exact False.elim (hg (FreeGroup.toWord_eq_nil_iff.mp hw))
  | cons a l =>
    rcases a with ⟨a,i⟩
    cases l with
    | nil => simpa [cost,costFrom,adjust] using hs a
    | cons b l =>
      rcases b with ⟨b,j⟩
      by_cases h : i=false ∧ j=true
      · obtain ⟨rfl,rfl⟩ := h
        have hab : a ≠ b := by
          intro he
          subst b
          apply FreeGroup.reduce.not (L₁ := g.toWord) (L₂ := []) (L₃ := l) (x := a) (b := false)
          rw [FreeGroup.reduce_toWord,hw]
          rfl
        rw [pair_cost]
        exact add_pos_of_pos_of_nonneg (hd a b hab) (cost_nonneg D l)
      · rw [cost_cons_pair]
        have ha : adjust D.d D.s (some (a,i)) (b,j)=0 := by
          cases i <;> cases j <;> simp_all [adjust]
        rw [ha,add_zero]
        exact add_pos_of_pos_of_nonneg (hs a) (cost_nonneg D ((b,j)::l))

theorem length_restrict (D : StarData A) (a b : A) :
    length D.d D.s ((FreeGroup.of a)⁻¹*FreeGroup.of b)=D.d a b := by
  by_cases h : a=b
  · subst b
    rw [inv_mul_cancel,length_zero,D.dz]
  · have he : (FreeGroup.of a)⁻¹*FreeGroup.of b =
        FreeGroup.mk [(a,false),(b,true)] := by
      rw [show FreeGroup.of a=FreeGroup.mk [(a,true)] by rfl,
        show FreeGroup.of b=FreeGroup.mk [(b,true)] by rfl,
        FreeGroup.inv_mk,FreeGroup.mul_mk]
      rfl
    unfold length
    rw [he,FreeGroup.toWord_mk]
    have hr : FreeGroup.reduce [(a,false),(b,true)] = [(a,false),(b,true)] := by
      simp [FreeGroup.reduce.cons,h]
    rw [hr,pair_cost]
    simp [cost,costFrom]

/-- Opposite order is expensive, even when the original two points are
arbitrarily close. This identifies the continuity obstruction. -/
theorem length_opposite (D : StarData A) (a b : A) (h : a ≠ b) :
    length D.d D.s (FreeGroup.of a*(FreeGroup.of b)⁻¹)=D.s a+D.s b := by
  have he : FreeGroup.of a*(FreeGroup.of b)⁻¹ =
      FreeGroup.mk [(a,true),(b,false)] := by
    rw [show FreeGroup.of a=FreeGroup.mk [(a,true)] by rfl,
      show FreeGroup.of b=FreeGroup.mk [(b,true)] by rfl,
      FreeGroup.inv_mk,FreeGroup.mul_mk]
    rfl
  unfold length
  rw [he,FreeGroup.toWord_mk]
  have hr : FreeGroup.reduce [(a,true),(b,false)] = [(a,true),(b,false)] := by
    simp [FreeGroup.reduce.cons,h]
  rw [hr]
  simp [cost,costFrom,adjust]

end Group
end Complete
#print axioms cost_invRev
#print axioms length_pos
#print axioms length_restrict
#print axioms length_opposite
end LeftWordCost


namespace LeftWordCost
section MetricCompletion
variable {A : Type u} [DecidableEq A]

/-- A positive star radius chosen linearly from the input metric. -/
def radius (d : A → A → ℝ) (o b : A) (x : A) : ℝ :=
  d x o+d o b

omit [DecidableEq A] in
theorem radius_add (d e : A → A → ℝ) (o b : A) :
    radius (d+e) o b=radius d o b+radius e o b := by
  funext x
  simp only [radius,Pi.add_apply]
  ring

omit [DecidableEq A] in
theorem radius_smul (t : ℝ) (d : A → A → ℝ) (o b : A) :
    radius (t • d) o b=t • radius d o b := by
  funext x
  simp only [radius,Pi.smul_apply,smul_eq_mul]
  ring

def Genuine (d : A → A → ℝ) : Prop :=
  (∀ x, d x x=0) ∧ (∀ x y, 0≤d x y) ∧
  (∀ x y, d x y=d y x) ∧ (∀ x y z, d x z≤d x y+d y z) ∧
  ∀ x y, x≠y → 0<d x y

def starOf (d : A → A → ℝ) (o b : A) (h : Genuine d) : StarData A where
  d := d
  s := radius d o b
  dz := h.1
  dn := h.2.1
  ds := h.2.2.1
  dt := h.2.2.2.1
  sn := fun x => add_nonneg (h.2.1 x o) (h.2.1 o b)
  st := by
    intro x y
    unfold radius
    linarith [h.2.2.2.1 x y o]
  cap := by
    intro x y
    unfold radius
    linarith [h.2.2.2.1 x o y,h.2.2.1 o y,h.2.1 o b]

def extension (o b : A) (d : A → A → ℝ) (x y : FreeGroup A) : ℝ :=
  length d (radius d o b) (x⁻¹*y)

theorem extension_add (o b : A) (d e : A → A → ℝ) :
    extension o b (d+e)=extension o b d+extension o b e := by
  funext x y
  simp only [extension,radius_add,length_add,Pi.add_apply]

theorem extension_smul (o b : A) (t : ℝ) (d : A → A → ℝ) :
    extension o b (t • d)=t • extension o b d := by
  funext x y
  simp only [extension,radius_smul,length_smul,Pi.smul_apply,smul_eq_mul]

theorem extension_left (o b : A) (d : A → A → ℝ) (g x y : FreeGroup A) :
    extension o b d (g*x) (g*y)=extension o b d x y := by
  unfold extension
  congr 1
  group

theorem extension_metric (o b : A) (hob : o≠b) (d : A → A → ℝ) (h : Genuine d) :
    (∀ x y, 0≤extension o b d x y) ∧
    (∀ x y, extension o b d x y=0 ↔ x=y) ∧
    (∀ x y, extension o b d x y=extension o b d y x) ∧
    (∀ x y z, extension o b d x z≤extension o b d x y+extension o b d y z) ∧
    (∀ a c, extension o b d (FreeGroup.of a) (FreeGroup.of c)=d a c) := by
  let D := starOf d o b h
  have hp (a : A) : 0<D.s a := by
    change 0<d a o+d o b
    exact add_pos_of_nonneg_of_pos (h.2.1 a o) (h.2.2.2.2 o b hob)
  have hn (g : FreeGroup A) : 0≤length D.d D.s g :=
    cost_nonneg D g.toWord
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro x y
    exact hn _
  · intro x y
    change length D.d D.s (x⁻¹*y)=0 ↔ x=y
    constructor
    · intro hz
      by_contra hxy
      have hg : x⁻¹*y≠1 := by
        intro he
        apply hxy
        have hh := congrArg (fun g => x*g) he
        simpa [mul_assoc] using hh.symm
      have hpos := length_pos D h.2.2.2.2 hp (x⁻¹*y) hg
      linarith
    · rintro rfl
      rw [inv_mul_cancel,length_zero D]
  · intro x y
    change length D.d D.s (x⁻¹*y)=length D.d D.s (y⁻¹*x)
    rw [← length_inv D (x⁻¹*y)]
    congr 1
    group
  · intro x y z
    change length D.d D.s (x⁻¹*z)≤length D.d D.s (x⁻¹*y)+length D.d D.s (y⁻¹*z)
    have he : (x⁻¹*y)*(y⁻¹*z)=x⁻¹*z := by group
    rw [← he]
    exact length_subadd D _ _
  · intro a c
    exact length_restrict D a c

/-- This particular algebraic construction can be continuous only when
the generator space is discrete. No impossibility for other extensions
is asserted. -/
theorem continuity_forces_discrete [TopologicalSpace A]
    [TopologicalSpace (FreeGroup A)] [IsTopologicalGroup (FreeGroup A)]
    (o b : A) (hob : o≠b) (d : A → A → ℝ) (h : Genuine d)
    (hof : Continuous (FreeGroup.of : A → FreeGroup A))
    (hcont : Continuous (length d (radius d o b))) :
    ∀ a : A, IsOpen ({a} : Set A) := by
  let D := starOf d o b h
  intro a
  let f : A → ℝ := fun c => length d (radius d o b) (FreeGroup.of a*(FreeGroup.of c)⁻¹)
  have hf : Continuous f := hcont.comp (continuous_const.mul hof.inv)
  have hp : 0 < D.s a := by
    change 0<d a o+d o b
    exact add_pos_of_nonneg_of_pos (h.2.1 a o) (h.2.2.2.2 o b hob)
  have he : f ⁻¹' Set.Iio (D.s a) = {a} := by
    ext c
    change f c < D.s a ↔ c=a
    constructor
    · intro hc
      by_contra hne
      have hv : f c = D.s a+D.s c := length_opposite D a c (Ne.symm hne)
      linarith [D.sn c]
    · intro heq
      subst c
      change length D.d D.s (FreeGroup.of a*(FreeGroup.of a)⁻¹)<D.s a
      rw [mul_inv_cancel,length_zero D]
      exact hp
  rw [← he]
  exact hf.isOpen_preimage _ isOpen_Iio

end MetricCompletion
#print axioms extension_metric
#print axioms extension_left
#print axioms extension_add
#print axioms continuity_forces_discrete
end LeftWordCost
