import Mathlib

set_option warningAsError true

open Set

namespace M460Cover

variable {X Y I : Type*}

def upper (K : X → Set Y) (C : Set Y) : Set X :=
  {q | K q ⊆ C}

def hit (K : X → Set Y) (C : Set Y) : Set X :=
  {q | (K q ∩ C).Nonempty}

/-- The complement of a negative observation is a hit, not a positive
    whole-fiber observation. -/
theorem complement_negative (K : X → Set Y) (C : Set Y) :
    (upper K Cᶜ)ᶜ = hit K C := by
  classical
  ext q
  change (¬ K q ⊆ Cᶜ) ↔ (K q ∩ C).Nonempty
  constructor
  · intro h
    by_contra hn
    apply h
    intro y hy hc
    exact hn ⟨y, hy, hc⟩
  · rintro ⟨y, hy, hc⟩ h
    exact h hy hc

variable [TopologicalSpace X]

theorem hit_closed (K : X → Set Y) (C : Set Y)
    (ho : IsOpen (upper K Cᶜ)) : IsClosed (hit K C) := by
  rw [← complement_negative]
  exact ho.isClosed_compl

theorem residual_closed (K : X → Set Y) (C : I → Set Y)
    (ho : ∀ i, IsOpen (upper K (C i)ᶜ)) (D : Set X)
    (hD : IsClosed D) :
    IsClosed (D ∩ ⋂ i, hit K (C i)) := by
  exact hD.inter (isClosed_iInter fun i => hit_closed K (C i) (ho i))

/-- If a countable-closure witness is covered by an open observation
    avoided by a tail, their common accumulation point is impossible. -/
theorem covered_prefix_no_collision {A B U : Set X} {p : X}
    (hU : IsOpen U) (ha : closure A ⊆ U) (hb : B ⊆ Uᶜ)
    (hp : p ∈ closure A) (hq : p ∈ closure B) : False := by
  exact (closure_minimal hb hU.isClosed_compl hq) (ha hp)

/-- A closed hit residual contains the complete closure of any set
    lying in it; the hypothesis is whole-fiber negative avoidance. -/
theorem closure_in_residual (K : X → Set Y) (C : I → Set Y)
    (ho : ∀ i, IsOpen (upper K (C i)ᶜ)) {B : Set X}
    (hB : ∀ q ∈ B, ∀ i, q ∉ upper K (C i)ᶜ) :
    closure B ⊆ ⋂ i, hit K (C i) := by
  apply closure_minimal
  · intro q hq
    apply Set.mem_iInter.mpr
    intro i
    rw [← complement_negative]
    exact hB q hq i
  · exact isClosed_iInter fun i => hit_closed K (C i) (ho i)

/-- All finite open tests are checked jointly, including observations
    chosen for labels other than the candidate p. -/
theorem joint_test (K : X → Set Y) {B : Set X} {p : X}
    (hp : p ∈ closure B) (C : Set Y) (P : Finset (Set X))
    (hC : IsOpen (upper K C)) (hpC : p ∈ upper K C)
    (hP : ∀ U ∈ P, IsOpen U) (hpP : ∀ U ∈ P, p ∈ U) :
    ∃ q ∈ B, q ∈ upper K C ∧ ∀ U ∈ P, q ∈ U := by
  classical
  let W : Set X := ⋂ U ∈ P, U
  have hW : IsOpen W := isOpen_biInter_finset hP
  have hpW : p ∈ W := by simpa [W] using hpP
  obtain ⟨q, hq⟩ := mem_closure_iff.mp hp (upper K C ∩ W)
    (hC.inter hW) ⟨hpC, hpW⟩
  refine ⟨q, hq.2, hq.1.1, ?_⟩
  simpa [W] using hq.1.2

section CompactRecovery

variable [TopologicalSpace Y] {J : Type*}

/-- Compactness turns failure of a joint hit into a finite
    negative witness. The index family can be uncountable. -/
theorem compact_finite_negative {L : Set Y} (hL : IsCompact L)
    (C : I → Set Y) (hC : ∀ i, IsClosed (C i))
    (hn : ¬ ∃ z ∈ L, ∀ i, z ∈ C i) :
    ∃ t : Finset I, ¬ ∃ z ∈ L, ∀ i ∈ t, z ∈ C i := by
  classical
  have hsub : L ⊆ ⋃ i, (C i)ᶜ := by
    intro z hz
    by_contra h
    apply hn
    refine ⟨z, hz, ?_⟩
    intro i
    by_contra hzC
    exact h (Set.mem_iUnion.mpr ⟨i, hzC⟩)
  obtain ⟨t, ht⟩ := hL.elim_finite_subcover (fun i => (C i)ᶜ)
    (fun i => (hC i).isOpen_compl) hsub
  refine ⟨t, ?_⟩
  rintro ⟨z, hz, hall⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (ht hz)
  obtain ⟨hit, hout⟩ := Set.mem_iUnion.mp hi
  exact hout (hall i hit)

omit [TopologicalSpace X] in
/-- Recover negative witnesses for the original fibers from a cover of
    the truncated hitting residual. All original cuts remain eligible;
    the cardinal count of finite subsets is separate. -/
theorem recover_negative_cuts (K : X → Set Y) (C : I → Set Y)
    (D : J → Set Y) (hK : ∀ q, IsCompact (K q))
    (hC : ∀ i, IsClosed (C i)) (hD : ∀ j, IsClosed (D j))
    (S : Set X)
    (hcover : ∀ q ∈ S, (∃ z ∈ K q, ∀ i, z ∈ C i) →
      ∃ j, ¬ ∃ z ∈ K q, z ∈ D j ∧ ∀ i, z ∈ C i) :
    ∀ q ∈ S,
      (∃ t : Finset I, ¬ ∃ z ∈ K q, ∀ i ∈ t, z ∈ C i) ∨
      (∃ (j : J) (t : Finset I), ¬ ∃ z ∈ K q,
        z ∈ D j ∧ ∀ i ∈ t, z ∈ C i) := by
  classical
  intro q hq
  by_cases h : ∃ z ∈ K q, ∀ i, z ∈ C i
  · obtain ⟨j, hj⟩ := hcover q hq h
    have hn : ¬ ∃ z ∈ K q ∩ D j, ∀ i, z ∈ C i := by
      rintro ⟨z, hz, hall⟩
      exact hj ⟨z, hz.1, hz.2, hall⟩
    obtain ⟨t, ht⟩ := compact_finite_negative
      ((hK q).inter_right (hD j)) C hC hn
    refine Or.inr ⟨j, t, ?_⟩
    rintro ⟨z, hz, hd, hall⟩
    exact ht ⟨z, ⟨hz, hd⟩, hall⟩
  · exact Or.inl (compact_finite_negative (hK q) C hC h)

end CompactRecovery

#print axioms complement_negative
#print axioms hit_closed
#print axioms residual_closed
#print axioms covered_prefix_no_collision
#print axioms closure_in_residual
#print axioms joint_test

#print axioms compact_finite_negative
#print axioms recover_negative_cuts

end M460Cover
