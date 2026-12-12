import Mathlib

set_option warningAsError true

open Set

namespace M460FreeRank

theorem free_cut_partition {X : Type*} [TopologicalSpace X]
    (A B : Set X) (hfree : Disjoint (closure A) (closure B)) :
    closure (A ∪ B) \ closure B = closure A := by
  rw [closure_union]
  ext x
  constructor
  · rintro ⟨hx, hn⟩
    rcases hx with ha | hb
    · exact ha
    · exact False.elim (hn hb)
  · intro hx
    refine ⟨Or.inl hx, ?_⟩
    intro hb
    exact Set.disjoint_left.mp hfree hx hb

theorem tail_core_decomposition {X : Type*}
    (S : Set X) (A B : ℕ → Set X)
    (hsplit : ∀ n, S = A n ∪ B n)
    (hd : ∀ n, Disjoint (A n) (B n)) :
    S \ (⋂ n, B n) = ⋃ n, A n := by
  classical
  ext x
  constructor
  · rintro ⟨hx, hn⟩
    by_contra hnot
    apply hn
    apply Set.mem_iInter.mpr
    intro n
    have hu : x ∈ A n ∪ B n := hsplit n ▸ hx
    rcases hu with ha | hb
    · exact False.elim (hnot (Set.mem_iUnion.mpr ⟨n, ha⟩))
    · exact hb
  · intro hx
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
    refine ⟨?_, ?_⟩
    · rw [hsplit n]
      exact Or.inl hn
    · intro hb
      exact Set.disjoint_left.mp (hd n) hn (Set.mem_iInter.mp hb n)

theorem core_cover_recovers {X I : Type*}
    (U : I → Set X) (S : Set X) (A B : ℕ → Set X)
    (hsplit : ∀ n, S = A n ∪ B n)
    (hprefix : ∀ n, ∃ t : Set I, t.Countable ∧ A n ⊆ ⋃ i ∈ t, U i)
    (hcore : ∃ t : Set I, t.Countable ∧ (S ∩ ⋂ n, B n) ⊆ ⋃ i ∈ t, U i) :
    ∃ t : Set I, t.Countable ∧ S ⊆ ⋃ i ∈ t, U i := by
  classical
  choose t ht hcover using hprefix
  obtain ⟨v, hv, hvc⟩ := hcore
  refine ⟨v ∪ ⋃ n, t n, hv.union (Set.countable_iUnion ht), ?_⟩
  intro x hx
  by_cases h : x ∈ ⋂ n, B n
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hvc ⟨hx, h⟩)
    obtain ⟨hiv, hix⟩ := Set.mem_iUnion.mp hi
    exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨Or.inl hiv, hix⟩⟩
  · have hex : ∃ n, x ∉ B n := by
      by_contra hnot
      apply h
      apply Set.mem_iInter.mpr
      intro n
      by_contra hn
      exact hnot ⟨n, hn⟩
    obtain ⟨n, hn⟩ := hex
    have hxA : x ∈ A n := by
      have hu : x ∈ A n ∪ B n := hsplit n ▸ hx
      exact hu.resolve_right hn
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcover n hxA)
    obtain ⟨hit, hix⟩ := Set.mem_iUnion.mp hi
    exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr
      ⟨Or.inr (Set.mem_iUnion.mpr ⟨n, hit⟩), hix⟩⟩

end M460FreeRank

#print axioms M460FreeRank.free_cut_partition
#print axioms M460FreeRank.tail_core_decomposition
#print axioms M460FreeRank.core_cover_recovers
