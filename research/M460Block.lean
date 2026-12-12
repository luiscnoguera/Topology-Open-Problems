import Mathlib
open Set

namespace M460Block

variable {X : Type*} [TopologicalSpace X]

/-- A terminal cut and a closed tail envelope give the intermediate cut. -/
theorem blockStep {A B E T : Set X}
    (hB : IsClosed B) (hE : IsClosed E) (hT : T ⊆ B ∪ E)
    (hb : Disjoint (closure A) B) (he : Disjoint (closure A) E) :
    Disjoint (closure A) (closure T) := by
  refine Set.disjoint_left.mpr ?_
  intro x ha ht
  rcases closure_minimal hT (hB.union hE) ht with b | e
  · exact Set.disjoint_left.mp hb ha b
  · exact Set.disjoint_left.mp he ha e

/-- Nested tail envelopes can be adjoined to the same terminal generator. -/
theorem nested {I : Type*} [Preorder I] {S : I → Set X}
    (hs : Antitone S) (E : Set X) :
    Antitone (fun i => closure (S i) ∪ E) := by
  intro i j hij
  exact union_subset_union (closure_mono (hs hij)) (Subset.rfl)

/-- The no-block hypothesis excludes even non-model infinite subsets
    with small closure, by reflection inside a model open complement. -/
theorem allInfiniteHit {K : Set X} {G : Set (Set X)} {Y : Set X}
    (reflect : ∀ D ∈ G, ∀ H : Set X, IsClosed H → H ⊆ K → H.Infinite →
      Disjoint H D → ∃ S : Set X, S ⊆ K ∩ Y ∧ S.Infinite ∧ Disjoint (closure S) D)
    (noBlock : ∀ S : Set X, S ⊆ K ∩ Y → S.Infinite →
      ∀ D ∈ G, ¬ Disjoint (closure S) D)
    (hK : IsClosed K) {B : Set X} (hb : B ⊆ K) (hi : B.Infinite)
    {D : Set X} (hd : D ∈ G) : ¬ Disjoint (closure B) D := by
  intro h
  obtain ⟨S, hs, hinf, he⟩ := reflect D hd _ isClosed_closure
    (closure_minimal hb hK) (hi.mono subset_closure) h
  exact noBlock S hs hinf D hd he

/-- Under the same obstruction every closed set inside K has finite
    remainder outside a fixed generator if it avoids that generator entirely. -/
theorem finiteOutside {K D : Set X}
    (hit : ∀ B : Set X, B ⊆ K → B.Infinite → ¬ Disjoint (closure B) D)
    {H : Set X} (hc : IsClosed H) (hs : H ⊆ K) (hd : Disjoint H D) :
    H.Finite := by
  by_contra h
  apply hit H hs h
  rwa [hc.closure_eq]

#print axioms blockStep
#print axioms nested
#print axioms allInfiniteHit
#print axioms finiteOutside
end M460Block
