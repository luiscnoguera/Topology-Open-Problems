import Mathlib

namespace SafeParameterCells
set_option autoImplicit false
set_option warningAsError true

variable {C P : Type}

/-- Paths in the fixed graph of certified cells. Shared parameters
supply actual overlap witnesses, not just matching invariants. -/
inductive Path (cell : C → Set P) : C → C → Prop
  | refl (i : C) : Path cell i i
  | step {i j k : C} : Path cell i j → (∃ p, p∈cell j ∧ p∈cell k) → Path cell i k

theorem path_sound (cell : C → Set P) (T : P → P → Prop)
    (htrans : ∀ p q r, T p q → T q r → T p r)
    (localCert : ∀ i p q, p∈cell i → q∈cell i → T p q)
    {i j : C} (h : Path cell i j) :
    ∀ p∈cell i, ∀ q∈cell j, T p q := by
  induction h with
  | refl =>
    intro p hp q hq
    exact localCert _ p q hp hq
  | step _ hmeet ih =>
    intro p hp q hq
    obtain ⟨w,hw,hw'⟩ := hmeet
    exact htrans p w q (ih p hp w hw) (localCert _ w q hw' hq)

def Active (cell : C → Set P) (data : Set P) (i : C) : Prop :=
  ∃ p, p∈cell i ∧ p∈data

def Common (cell : C → Set P) (data : Set P) (anchor : C) : Prop :=
  ∀ i, Active cell data i → Path cell anchor i

theorem common_mono (cell : C → Set P) {data small : Set P} (hs : small⊆data)
    (anchor : C) (h : Common cell data anchor) :
    Common cell small anchor := by
  intro i hi
  obtain ⟨p,hp,hd⟩ := hi
  exact h i ⟨p,hp,hs hd⟩

theorem common_iff_excluded (cell : C → Set P) (data : Set P) (anchor : C) :
    Common cell data anchor ↔ ∀ i, ¬ Path cell anchor i → ¬ Active cell data i := by
  classical
  constructor
  · intro h i hi ha
    exact hi (h i ha)
  · intro h i ha
    by_contra hn
    exact h i hn ha

theorem common_output (cell : C → Set P) (data : Set P) (anchor : C)
    (T : P → P → Prop) (htrans : ∀ p q r, T p q → T q r → T p r)
    (localCert : ∀ i p q, p∈cell i → q∈cell i → T p q)
    (cover : ∀ p∈data, ∃ i, p∈cell i)
    (h : Common cell data anchor) (v : P) (hv : v∈cell anchor) :
    ∀ p∈data, T v p := by
  intro p hp
  obtain ⟨i,hi⟩ := cover p hp
  exact path_sound cell T htrans localCert (h i ⟨p,hi,hp⟩) v hv p hi

#print axioms path_sound
#print axioms common_mono
#print axioms common_iff_excluded
#print axioms common_output
end SafeParameterCells
