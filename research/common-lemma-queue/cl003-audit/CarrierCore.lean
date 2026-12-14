import Mathlib

namespace CL003Audit
open Set

/-- From failure of finite capture, choose countably many points whose carrier
incidences are pairwise disjoint. This uses only the finite-incidence data. -/
theorem disjointIncidenceSequence {X I : Type*}
    (P : I → Set X) (K : Set X) (inc : X → Finset I)
    (hinc : ∀ x i, i ∈ inc x ↔ x ∈ P i)
    (hfail : ∀ s : Finset I, ∃ x ∈ K, ∀ i ∈ s, x ∉ P i) :
    ∃ f : ℕ → X, (∀ n, f n ∈ K) ∧
      ∀ n m, n < m → ∀ i, f n ∈ P i → f m ∉ P i := by
  classical
  let pick : Finset I → X := fun s => Classical.choose (hfail s)
  have hp : ∀ s : Finset I, pick s ∈ K ∧ ∀ i ∈ s, pick s ∉ P i :=
    fun s => Classical.choose_spec (hfail s)
  let used : ℕ → Finset I := Nat.rec ∅ (fun _ s => s ∪ inc (pick s))
  let f : ℕ → X := fun n => pick (used n)
  have hstep : ∀ n, used (n+1) = used n ∪ inc (f n) := fun _ => rfl
  have hmono : Monotone used := by
    apply monotone_nat_of_le_succ
    intro n
    rw [hstep]
    exact Finset.subset_union_left
  refine ⟨f, fun n => (hp (used n)).1, ?_⟩
  intro n m hnm i hi
  have h1 : i ∈ inc (f n) := (hinc _ _).2 hi
  have h2 : i ∈ used (n+1) := by
    rw [hstep]
    exact Finset.mem_union.mpr (Or.inr h1)
  exact (hp (used m)).2 i (hmono (Nat.succ_le_of_lt hnm) h2)

/-- Any subset of a sequence with disjoint carrier incidence has at most
one point in each carrier. -/
theorem subsingletonTraces {X I : Type*}
    (P : I → Set X) (f : ℕ → X)
    (hsep : ∀ n m, n < m → ∀ i, f n ∈ P i → f m ∉ P i)
    (D : Set X) (hD : D ⊆ range f) :
    ∀ i, (D ∩ P i).Subsingleton := by
  intro i x hx y hy
  obtain ⟨n, hn⟩ := hD hx.1
  obtain ⟨m, hm⟩ := hD hy.1
  have hxn : f n ∈ P i := by rw [hn]; exact hx.2
  have hym : f m ∈ P i := by rw [hm]; exact hy.2
  rcases lt_trichotomy n m with h | h | h
  · exact False.elim (hsep n m h i hxn hym)
  · rw [← hn, ← hm, h]
  · exact False.elim (hsep m n h i hym hxn)

/-- The determining property plus a T1 trace criterion closes every
subset of the selected range. -/
theorem everySelectedSubsetClosed {X I : Type*} [TopologicalSpace X]
    (P : I → Set X) (f : ℕ → X)
    (hsep : ∀ n m, n < m → ∀ i, f n ∈ P i → f m ∉ P i)
    (hdet : ∀ D : Set X, (∀ i, (D ∩ P i).Subsingleton) → IsClosed D) :
    ∀ D : Set X, D ⊆ range f → IsClosed D :=
  fun D hD => hdet D (subsingletonTraces P f hsep D hD)

/-- Components of the incidence graph have full or empty carrier traces.
The closedness criterion is the determining-cover property, not an
assumption that the components themselves are open. -/
theorem componentClopen {X I C : Type*} [TopologicalSpace X]
    (P : I → Set X) (c : I → C)
    (hjoin : ∀ i j, (P i ∩ P j).Nonempty → c i = c j)
    (hdet : ∀ A : Set X,
      (∀ i, A ∩ P i = ∅ ∨ A ∩ P i = P i) → IsClosed A)
    (J : Set C) :
    IsClosed {x : X | ∃ i, c i ∈ J ∧ x ∈ P i} ∧
    IsOpen {x : X | ∃ i, c i ∈ J ∧ x ∈ P i} := by
  classical
  let A : Set X := {x | ∃ i, c i ∈ J ∧ x ∈ P i}
  have htrace : ∀ i, A ∩ P i = ∅ ∨ A ∩ P i = P i := by
    intro i
    by_cases hi : c i ∈ J
    · right
      ext x
      constructor
      · exact fun hx => hx.2
      · exact fun hx => ⟨⟨i, hi, hx⟩, hx⟩
    · left
      apply Set.eq_empty_iff_forall_not_mem.mpr
      intro x hx
      obtain ⟨j, hj, hxj⟩ := hx.1
      have he := hjoin i j ⟨x, hx.2, hxj⟩
      exact hi (he.symm ▸ hj)
  have hc : IsClosed A := hdet A htrace
  have hco : IsClosed Aᶜ := by
    apply hdet
    intro i
    rcases htrace i with h | h
    · right
      ext x
      constructor
      · exact fun hx => hx.2
      · intro hx
        refine ⟨?_, hx⟩
        intro hxA
        have hmem : x ∈ A ∩ P i := ⟨hxA, hx⟩
        rw [h] at hmem
        exact hmem
    · left
      apply Set.eq_empty_iff_forall_not_mem.mpr
      intro x hx
      apply hx.1
      have hmem : x ∈ A ∩ P i := by rw [h]; exact hx.2
      exact hmem.1
  exact ⟨hc, by simpa only [compl_compl] using hco.isOpen_compl⟩

#print axioms disjointIncidenceSequence
#print axioms subsingletonTraces
#print axioms everySelectedSubsetClosed
#print axioms componentClopen
end CL003Audit
