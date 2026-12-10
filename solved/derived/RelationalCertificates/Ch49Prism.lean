import Mathlib

/-! Robust box inequalities and exact two-state path optimization.
The tubular geometry and prism interpolation crosswalk are in the proof note. -/
namespace PrismCertificates
set_option autoImplicit false
set_option warningAsError true

section Box
variable {I V : Type} [LinearOrder V]

def Box (l u g : I → V) : Prop := ∀ i, l i ≤ g i ∧ g i ≤ u i
def low (l f : I → V) (r : I → Bool) (i : I) : V := if r i then f i else l i
def high (u f : I → V) (r : I → Bool) (i : I) : V := if r i then f i else u i

theorem tighten_iff (l u f : I → V) (r : I → Bool) (g : I → V)
    (hf : Box l u f) :
    Box (low l f r) (high u f r) g ↔
      Box l u g ∧ ∀ i, r i = true → g i = f i := by
  constructor
  · intro h
    constructor
    · intro i
      have hi := h i
      cases hr : r i with
      | false => simpa [low, high, hr] using hi
      | true =>
        have he : g i = f i := le_antisymm
          (by simpa [high, hr] using hi.2)
          (by simpa [low, hr] using hi.1)
        rw [he]
        exact hf i
    · intro i hr
      have hi := h i
      exact le_antisymm (by simpa [high, hr] using hi.2)
        (by simpa [low, hr] using hi.1)
  · rintro ⟨hg, he⟩ i
    cases hr : r i with
    | false => simpa [low, high, hr] using hg i
    | true => simp [low, high, hr, he i hr]

theorem pair_iff (l u : I → V) (h : ∀ i, l i ≤ u i) {i j : I} (hne : i ≠ j) :
    (∀ g, Box l u g → g i < g j) ↔ u i < l j := by
  classical
  constructor
  · intro hall
    let g : I → V := fun p => if p = i then u p else l p
    have hg : Box l u g := by
      intro p
      by_cases hp : p = i
      · simp [g, hp, h i]
      · simp [g, hp, h p]
    simpa [g, Ne.symm hne] using hall g hg
  · intro hh g hg
    exact (hg i).2.trans_lt (hh.trans_le (hg j).1)

theorem bottom_iff [Zero V] (l u : I → V) (h : ∀ i, l i ≤ u i) (i : I) :
    (∀ g, Box l u g → g i < 0) ↔ u i < 0 := by
  constructor
  · intro hg
    exact hg u (fun j => ⟨h j, le_rfl⟩)
  · intro hi g hg
    exact (hg i).2.trans_lt hi

theorem top_iff [Zero V] (l u : I → V) (h : ∀ i, l i ≤ u i) (i : I) :
    (∀ g, Box l u g → 0 < g i) ↔ 0 < l i := by
  constructor
  · intro hg
    exact hg l (fun j => ⟨le_rfl, h j⟩)
  · intro hi g hg
    exact hi.trans_le (hg i).1

def Good [Zero V] (B T : I → Prop) (E : I → I → Prop) (g : I → V) : Prop :=
  (∀ i, B i → g i < 0) ∧ (∀ i, T i → 0 < g i) ∧ ∀ i j, E i j → g i < g j
def GoodBounds [Zero V] (B T : I → Prop) (E : I → I → Prop) (l u : I → V) : Prop :=
  (∀ i, B i → u i < 0) ∧ (∀ i, T i → 0 < l i) ∧ ∀ i j, E i j → u i < l j

theorem criterion [Zero V] (B T : I → Prop) (E : I → I → Prop)
    (hE : ∀ i j, E i j → i ≠ j)
    (l u : I → V) (h : ∀ i, l i ≤ u i) :
    (∀ g, Box l u g → Good B T E g) ↔ GoodBounds B T E l u := by
  constructor
  · intro hall
    exact ⟨fun i hi => (bottom_iff l u h i).mp (fun g hg => (hall g hg).1 i hi),
      fun i hi => (top_iff l u h i).mp (fun g hg => (hall g hg).2.1 i hi),
      fun i j hij => (pair_iff l u h (hE i j hij)).mp (fun g hg => (hall g hg).2.2 i j hij)⟩
  · rintro ⟨hb, ht, he⟩ g hg
    exact ⟨fun i hi => (bottom_iff l u h i).mpr (hb i hi) g hg,
      fun i hi => (top_iff l u h i).mpr (ht i hi) g hg,
      fun i j hij => (pair_iff l u h (hE i j hij)).mpr (he i j hij) g hg⟩

theorem readings_criterion [Zero V] (B T : I → Prop) (E : I → I → Prop)
    (hE : ∀ i j, E i j → i ≠ j) (l u f : I → V) (r : I → Bool)
    (hf : Box l u f) :
    (∀ g, Box l u g → (∀ i, r i = true → g i = f i) → Good B T E g) ↔
      GoodBounds B T E (low l f r) (high u f r) := by
  have h : ∀ i, low l f r i ≤ high u f r i := by
    intro i
    cases hr : r i <;> simp [low, high, hr, (hf i).1.trans (hf i).2]
  rw [← criterion B T E hE _ _ h]
  constructor
  · intro hall g hg
    obtain ⟨hb, hr⟩ := (tighten_iff l u f r g hf).mp hg
    exact hall g hb hr
  · intro hall g hb hr
    exact hall g ((tighten_iff l u f r g hf).mpr ⟨hb,hr⟩)
end Box

theorem triangle_positive (w₀ w₁ w₂ x₀ x₁ x₂ : ℝ)
    (h₀ : 0 ≤ w₀) (h₁ : 0 ≤ w₁) (h₂ : 0 ≤ w₂)
    (hs : w₀+w₁+w₂=1) (hx₀ : 0 < x₀) (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) :
    0 < w₀*x₀+w₁*x₁+w₂*x₂ := by
  have hn₀ := mul_nonneg h₀ hx₀.le
  have hn₁ := mul_nonneg h₁ hx₁.le
  have hn₂ := mul_nonneg h₂ hx₂.le
  by_cases hp₀ : 0 < w₀
  · have hp := mul_pos hp₀ hx₀
    linarith
  by_cases hp₁ : 0 < w₁
  · have hp := mul_pos hp₁ hx₁
    linarith
  have hp₂ : 0 < w₂ := by linarith
  have hp := mul_pos hp₂ hx₂
  linarith

structure Node (V : Type) where
  lo : V
  hi : V
  actual : V
  cost : ℕ
  offered : Bool
def Node.lower {V : Type} (n : Node V) (r : Bool) : V := if r then n.actual else n.lo
def Node.upper {V : Type} (n : Node V) (r : Bool) : V := if r then n.actual else n.hi

structure Stage where
  cost : ℕ
  allowed : Bool → Bool → Bool

def localTest {V : Type} [LinearOrder V] [Zero V]
    (n : Node V) (prev : Option (Node V)) (first last p b : Bool) : Prop :=
  (b = true → n.offered = true) ∧ (first = true → n.upper b < 0) ∧
  (last = true → 0 < n.lower b) ∧ (∀ old, prev = some old → old.upper p < n.lower b)

def makeStage {V : Type} [LinearOrder V] [Zero V]
    (n : Node V) (prev : Option (Node V)) (first last : Bool) : Stage :=
  ⟨n.cost,fun p b =>
    (!b || n.offered) && (!first || decide (n.upper b < 0)) &&
    (!last || decide (0 < n.lower b)) &&
    (match prev with | none => true | some old => decide (old.upper p < n.lower b))⟩

theorem stage_iff {V : Type} [LinearOrder V] [Zero V]
    (n : Node V) (prev : Option (Node V)) (first last p b : Bool) :
    (makeStage n prev first last).allowed p b = true ↔ localTest n prev first last p b := by
  cases prev <;> cases first <;> cases last <;> cases b <;>
    simp [makeStage, localTest, and_assoc]

def Within (x : Option ℕ) (budget : ℕ) : Prop := ∃ c, x = some c ∧ c ≤ budget
def best : Option ℕ → Option ℕ → Option ℕ
  | none, y => y
  | x, none => x
  | some x, some y => some (min x y)
def addCost (w : ℕ) (x : Option ℕ) : Option ℕ := x.map (w+·)
def readCost (s : Stage) (b : Bool) : ℕ := if b then s.cost else 0
def choice (s : Stage) (p b : Bool) (tail : Option ℕ) : Option ℕ :=
  if s.allowed p b then addCost (readCost s b) tail else none

theorem within_best (x y : Option ℕ) (budget : ℕ) :
    Within (best x y) budget ↔ Within x budget ∨ Within y budget := by
  cases x <;> cases y <;> simp [Within, best, min_le_iff]

theorem within_add (w : ℕ) (x : Option ℕ) (budget : ℕ) :
    Within (addCost w x) budget ↔ w ≤ budget ∧ Within x (budget-w) := by
  cases x with
  | none => simp [Within, addCost]
  | some c => simp [Within, addCost]; omega

theorem within_choice (s : Stage) (p b : Bool) (tail : Option ℕ) (budget : ℕ) :
    Within (choice s p b tail) budget ↔ s.allowed p b = true ∧
      readCost s b ≤ budget ∧ Within tail (budget-readCost s b) := by
  cases h : s.allowed p b with
  | false => simp [choice, h, Within]
  | true => simp [choice, h, within_add]

/-- The pair carries both conditional minima. One recursive call per stage. -/
def dp : List Stage → Option ℕ × Option ℕ
  | [] => (some 0, some 0)
  | s::ss =>
    let d := dp ss
    (best (choice s false false d.1) (choice s false true d.2),
     best (choice s true false d.1) (choice s true true d.2))

def value (ss : List Stage) (p : Bool) : Option ℕ := if p then (dp ss).2 else (dp ss).1
def Feasible : List Stage → Bool → ℕ → Prop
  | [], _, _ => True
  | s::ss, p, budget => ∃ b : Bool, s.allowed p b = true ∧
      readCost s b ≤ budget ∧ Feasible ss b (budget-readCost s b)

theorem value_cons (s : Stage) (ss : List Stage) (p : Bool) :
    value (s::ss) p = best (choice s p false (value ss false))
      (choice s p true (value ss true)) := by
  cases p <;> rfl

theorem optimum (ss : List Stage) (p : Bool) (budget : ℕ) :
    Within (value ss p) budget ↔ Feasible ss p budget := by
  induction ss generalizing p budget with
  | nil => cases p <;> simp [value, dp, Within, Feasible]
  | cons s ss ih =>
    simp only [value_cons, within_best, within_choice, ih, Feasible]
    constructor
    · rintro (h | h)
      · exact ⟨false, h⟩
      · exact ⟨true, h⟩
    · rintro ⟨b,h⟩
      cases b
      · exact Or.inl h
      · exact Or.inr h

theorem minimum_spec (ss : List Stage) (p : Bool) (c : ℕ)
    (h : value ss p = some c) : ∀ budget, Feasible ss p budget ↔ c ≤ budget := by
  intro budget
  rw [← optimum, h]
  simp [Within]

theorem impossible_spec (ss : List Stage) (p : Bool) (h : value ss p = none) :
    ∀ budget, ¬ Feasible ss p budget := by
  intro budget
  rw [← optimum, h]
  simp [Within]


/-- A concrete sequence of binary decisions with its exact summed cost. -/
inductive Selection : List Stage → Bool → ℕ → Prop
  | nil (p : Bool) : Selection [] p 0
  | cons {s : Stage} {ss : List Stage} {p b : Bool} {c : ℕ} :
      s.allowed p b = true → Selection ss b c →
        Selection (s::ss) p (readCost s b+c)

theorem feasible_selection (ss : List Stage) (p : Bool) (budget : ℕ) :
    Feasible ss p budget ↔ ∃ c, Selection ss p c ∧ c ≤ budget := by
  induction ss generalizing p budget with
  | nil =>
    constructor
    · intro _
      exact ⟨0, Selection.nil p, Nat.zero_le _⟩
    · intro _
      trivial
  | cons s ss ih =>
    constructor
    · rintro ⟨b,hb,hw,hf⟩
      obtain ⟨c,hc,hle⟩ := (ih b _).mp hf
      exact ⟨readCost s b+c, Selection.cons hb hc, by omega⟩
    · rintro ⟨c,hc,hle⟩
      cases hc with
      | cons hb hs =>
        refine ⟨_,hb,by omega,(ih _ _).mpr ⟨_,hs,by omega⟩⟩

theorem optimum_selection (ss : List Stage) (p : Bool) (budget : ℕ) :
    Within (value ss p) budget ↔ ∃ c, Selection ss p c ∧ c ≤ budget :=
  (optimum ss p budget).trans (feasible_selection ss p budget)

#print axioms feasible_selection
#print axioms optimum_selection

namespace Tests
def bottom : Node ℤ := ⟨-4,-4,-4,1,false⟩
def left : Node ℤ := ⟨-3,2,-1,2,true⟩
def right (offer : Bool) : Node ℤ := ⟨-2,3,1,7,offer⟩
def top : Node ℤ := ⟨4,4,4,1,false⟩
def sample (offer : Bool) : List Stage :=
  [makeStage bottom none true false,
   makeStage left (some bottom) false false,
   makeStage (right offer) (some left) false false,
   makeStage top (some (right offer)) false true]
theorem both_needed : value (sample true) false = some 9 := by decide
theorem restricted : value (sample false) false = none := by decide
theorem neither_single :
    (makeStage (right true) (some left) false false).allowed true false = false ∧
    (makeStage (right true) (some left) false false).allowed false true = false := by decide
end Tests

#print axioms tighten_iff
#print axioms pair_iff
#print axioms readings_criterion
#print axioms triangle_positive
#print axioms stage_iff
#print axioms optimum
#print axioms minimum_spec
#print axioms impossible_spec
#print axioms Tests.both_needed
#print axioms Tests.restricted
#print axioms Tests.neither_single
end PrismCertificates
