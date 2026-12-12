import Mathlib

set_option warningAsError true

open Set

namespace M459M460Recovery

variable {X I : Type*} [TopologicalSpace X] [LT I]

def initialSeg (f : I → X) (i : I) : Set X :=
  {x | ∃ j, j < i ∧ f j = x}

def tail (f : I → X) (i : I) : Set X :=
  {x | ∃ j, ¬ j < i ∧ f j = x}

/-- Countable tightness and boundedness of countable index sets are
    explicit premises, rather than a claim about arbitrary index types. -/
theorem bounded_closure (f : I → X)
    (tight : ∀ (s : Set X) (p : X), p ∈ closure s →
      ∃ a : Set X, a.Countable ∧ a ⊆ s ∧ p ∈ closure a)
    (bounded : ∀ a : Set X, a.Countable → a ⊆ range f →
      ∃ i : I, a ⊆ initialSeg f i)
    (p : X) (hp : p ∈ closure (range f)) :
    ∃ i : I, p ∈ closure (initialSeg f i) := by
  obtain ⟨a, ha, has, hap⟩ := tight (range f) p hp
  obtain ⟨i, hi⟩ := bounded a ha has
  exact ⟨i, closure_mono hi hap⟩

/-- A point adhering to all tails must witness a failure of freedom. -/
theorem closure_collision (f : I → X) (p : X)
    (hprefix : ∃ i : I, p ∈ closure (initialSeg f i))
    (htail : ∀ i : I, p ∈ closure (tail f i)) :
    ∃ i : I, p ∈ closure (initialSeg f i) ∩ closure (tail f i) := by
  obtain ⟨i, hi⟩ := hprefix
  exact ⟨i, hi, htail i⟩

theorem no_free_tail_point (f : I → X) (p : X)
    (hfree : ∀ i : I, Disjoint (closure (initialSeg f i)) (closure (tail f i)))
    (hprefix : ∃ i : I, p ∈ closure (initialSeg f i))
    (htail : ∀ i : I, p ∈ closure (tail f i)) : False := by
  obtain ⟨i, hi⟩ := closure_collision f p hprefix htail
  exact (Set.disjoint_left.mp (hfree i)) hi.1 hi.2

/-- Prefix is inside an open observation, tail is outside it. The
    collision is therefore on its boundary, not merely in its closure. -/
theorem boundary_collision {A B U : Set X} {p : X}
    (hU : IsOpen U) (ha : A ⊆ U) (hb : B ⊆ Uᶜ)
    (hp : p ∈ closure A) (hq : p ∈ closure B) :
    p ∈ closure U ∩ Uᶜ := by
  exact ⟨closure_mono ha hp, closure_minimal hb hU.isClosed_compl hq⟩

/-- Same closed observation but different open membership forces a
    boundary witness. No regularity or countability is implicit. -/
theorem same_closure_boundary {U V : Set X} {p : X}
    (h : closure U = closure V) (hp : p ∈ V) (hn : p ∉ U) :
    p ∈ closure U ∩ Uᶜ := by
  exact ⟨h.symm ▸ (subset_closure hp), hn⟩

#print axioms bounded_closure
#print axioms closure_collision
#print axioms no_free_tail_point
#print axioms boundary_collision
#print axioms same_closure_boundary

end M459M460Recovery
