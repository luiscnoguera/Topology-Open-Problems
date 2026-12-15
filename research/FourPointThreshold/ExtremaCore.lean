import Mathlib

namespace FourPointThreshold

def IsMin {Q : Type*} [PartialOrder Q] (a : Q) : Prop :=
  ∀ b, b ≤ a → b = a

def IsMax {Q : Type*} [PartialOrder Q] (a : Q) : Prop :=
  ∀ b, a ≤ b → b = a

def IsolatedClass {Q : Type*} [PartialOrder Q] (a : Q) : Prop :=
  IsMin a ∧ IsMax a

/-- An extremum below a nonisolated order class cannot itself be isolated. -/
theorem min_not_max {Q : Type*} [PartialOrder Q] {a q : Q}
    (ha : IsMin a) (h : a ≤ q) (hq : ¬ IsolatedClass q) : ¬ IsMax a := by
  intro hm
  have he := hm q h
  subst q
  exact hq ⟨ha, hm⟩

theorem max_not_min {Q : Type*} [PartialOrder Q] {a q : Q}
    (ha : IsMax a) (h : q ≤ a) (hq : ¬ IsolatedClass q) : ¬ IsMin a := by
  intro hm
  have he := hm q h
  subst q
  exact hq ⟨hm, ha⟩

/-- The exact extremal obstruction: if no nonisolated minimal class is
below every nonisolated class, and dually, four distinct extrema exist. -/
theorem four_extrema {Q : Type*} [PartialOrder Q]
    (q : Q) (hq : ¬ IsolatedClass q)
    (hdown : ∀ x : Q, ∃ a : Q, IsMin a ∧ a ≤ x)
    (hup : ∀ x : Q, ∃ a : Q, IsMax a ∧ x ≤ a)
    (hmin : ∀ a : Q, IsMin a → ¬ IsMax a →
      ∃ x : Q, ¬ IsolatedClass x ∧ ¬ a ≤ x)
    (hmax : ∀ a : Q, IsMax a → ¬ IsMin a →
      ∃ x : Q, ¬ IsolatedClass x ∧ ¬ x ≤ a) :
    ∃ a b c d : Q, IsMin a ∧ IsMin b ∧ IsMax c ∧ IsMax d ∧
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  obtain ⟨a,ha,haq⟩ := hdown q
  have han := min_not_max ha haq hq
  obtain ⟨x,hx,hax⟩ := hmin a ha han
  obtain ⟨b,hb,hbx⟩ := hdown x
  have hbn := min_not_max hb hbx hx
  obtain ⟨c,hc,hqc⟩ := hup q
  have hcn := max_not_min hc hqc hq
  obtain ⟨y,hy,hyc⟩ := hmax c hc hcn
  obtain ⟨d,hd,hyd⟩ := hup y
  refine ⟨a,b,c,d,ha,hb,hc,hd,?_,?_,?_,?_,?_,?_⟩
  · intro h
    subst b
    exact hax hbx
  · intro h
    exact han (h.symm ▸ hc)
  · intro h
    exact han (h.symm ▸ hd)
  · intro h
    exact hbn (h.symm ▸ hc)
  · intro h
    exact hbn (h.symm ▸ hd)
  · intro h
    subst d
    exact hyc hyd

/-- At most one of a collection of separated blocks can meet a
small neighbourhood. -/
theorem at_most_one_near {X I : Type*} (R E : X → X → Prop)
    (block : X → I)
    (hs : ∀ x y, R x y → R y x)
    (hcomp : ∀ x y z, R x y → R y z → E x z)
    (hsep : ∀ x y, E x y → block x = block y)
    {x y z : X} (hx : R z x) (hy : R z y) :
    block x = block y := hsep _ _ (hcomp _ _ _ (hs _ _ hx) hy)

/-- Two disjoint nonempty sets cannot both meet a neighbourhood when
the corresponding labels are unique. -/
theorem two_choices {X : Type*} (R : X → X → Prop)
    (A B : Set X) (z : X)
    (h : ∀ a ∈ A, ∀ b ∈ B, R z a → R z b → False) :
    (∀ a ∈ A, ¬ R z a) ∨ (∀ b ∈ B, ¬ R z b) := by
  classical
  by_cases ha : ∀ a ∈ A, ¬ R z a
  · exact Or.inl ha
  · right
    push_neg at ha
    obtain ⟨a,ha,hza⟩ := ha
    intro b hb hzb
    exact h a ha b hb hza hzb

#print axioms min_not_max
#print axioms max_not_min
#print axioms four_extrema
#print axioms at_most_one_near
#print axioms two_choices

end FourPointThreshold
