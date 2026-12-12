import Mathlib

set_option warningAsError true

open Set

namespace M460Stone

variable {X Y : Type*} [TopologicalSpace X]

/-- Countable closure saturation: a single step is already stable. -/
def cHull (s : Set X) : Set X :=
  {x | ∃ a : Set X, a.Countable ∧ a ⊆ s ∧ x ∈ closure a}

theorem subset_cHull (s : Set X) : s ⊆ cHull s := by
  intro x hx
  refine ⟨{x}, Set.countable_singleton x, ?_, subset_closure (by simp)⟩
  simpa using hx

theorem cHull_mono {s t : Set X} (h : s ⊆ t) : cHull s ⊆ cHull t := by
  rintro x ⟨a, ha, has, hx⟩
  exact ⟨a, ha, has.trans h, hx⟩

theorem cHull_countable (s : Set X) (hs : s.Countable) :
    cHull s = closure s := by
  apply Set.Subset.antisymm
  · rintro x ⟨a, _, ha, hx⟩
    exact closure_mono ha hx
  · intro x hx
    exact ⟨s, hs, subset_rfl, hx⟩

theorem cHull_idem (s : Set X) : cHull (cHull s) = cHull s := by
  classical
  apply Set.Subset.antisymm
  · rintro x ⟨a, ha, has, hx⟩
    have witness : ∀ y : a, ∃ b : Set X,
        b.Countable ∧ b ⊆ s ∧ (y : X) ∈ closure b := by
      intro y
      exact has y.property
    choose b hb hbs hby using witness
    let d : Set X := ⋃ y : a, b y
    letI : Countable a := ha.to_subtype
    have hd : d.Countable := Set.countable_iUnion hb
    have hds : d ⊆ s := by
      intro z hz
      obtain ⟨y, hy⟩ := Set.mem_iUnion.mp hz
      exact hbs y hy
    have hac : a ⊆ closure d := by
      intro y hy
      exact closure_mono (Set.subset_iUnion b ⟨y, hy⟩) (hby ⟨y, hy⟩)
    have hxd : x ∈ closure d := by
      have hh := closure_mono hac hx
      simpa only [closure_closure] using hh
    exact ⟨d, hd, hds, hxd⟩
  · exact subset_cHull (cHull s)

theorem cHull_union (s t : Set X) :
    cHull (s ∪ t) = cHull s ∪ cHull t := by
  apply Set.Subset.antisymm
  · rintro x ⟨a, ha, hast, hx⟩
    have hsplit : a = (a ∩ s) ∪ (a ∩ t) := by
      ext y
      constructor
      · intro hy
        rcases hast hy with h | h
        · exact Or.inl ⟨hy, h⟩
        · exact Or.inr ⟨hy, h⟩
      · rintro (h | h)
        · exact h.1
        · exact h.1
    rw [hsplit, closure_union] at hx
    rcases hx with h | h
    · exact Or.inl ⟨a ∩ s, ha.mono inter_subset_left, inter_subset_right, h⟩
    · exact Or.inr ⟨a ∩ t, ha.mono inter_subset_left, inter_subset_right, h⟩
  · intro x hx
    rcases hx with h | h
    · exact cHull_mono subset_union_left h
    · exact cHull_mono subset_union_right h

/-- If a whole-fiber observation is open, accumulation forces that
    observation to retain a witness in the indexed set. -/
theorem whole_fiber_closure (K : X → Set Y) (s : Set X) (p : X)
    (hp : p ∈ closure s) (C : Set Y)
    (hopen : IsOpen {q | K q ⊆ C}) (hC : K p ⊆ C) :
    ∃ q ∈ s, K q ⊆ C := by
  have h := mem_closure_iff.mp hp {q | K q ⊆ C} hopen hC
  obtain ⟨q, hq⟩ := h
  exact ⟨q, hq.2, hq.1⟩

/-- A clopen (or other observation) avoiding every other fiber would
    contradict a countable closure witness. -/
theorem no_countable_escape (K : X → Set Y) (p : X)
    (tight : ∀ s : Set X, p ∈ closure s →
      ∃ a : Set X, a.Countable ∧ a ⊆ s ∧ p ∈ closure a)
    (sep : ∀ a : Set X, a.Countable → p ∉ a →
      ∃ C : Set Y, IsOpen {q | K q ⊆ C} ∧ K p ⊆ C ∧
        ∀ q ∈ a, ¬ K q ⊆ C) :
    p ∉ closure ({p}ᶜ : Set X) := by
  intro hp
  obtain ⟨a, ha, has, hpa⟩ := tight _ hp
  have hnot : p ∉ a := by
    intro h
    exact (has h) (by simp)
  obtain ⟨C, ho, hC, havoid⟩ := sep a ha hnot
  obtain ⟨q, hq, hsub⟩ := whole_fiber_closure K a p hpa C ho hC
  exact havoid q hq hsub

#print axioms subset_cHull
#print axioms cHull_mono
#print axioms cHull_countable
#print axioms cHull_idem
#print axioms cHull_union
#print axioms whole_fiber_closure
#print axioms no_countable_escape

end M460Stone
