import Mathlib
open Set
namespace M460CAPReflection

/-- A cover of the complete accumulation set by bounded prefix closures
    localizes a witness from the intersection of the proposed cuts. -/
theorem coveredWitness {X I : Type*} {S : Set X} {H E : I → Set X}
    (hcover : S ⊆ ⋃ i, H i) :
    S ∩ (⋂ i, E i) ⊆ ⋃ i, S ∩ H i ∩ E i := by
  intro x hx
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcover hx.1)
  exact Set.mem_iUnion.mpr ⟨i, ⟨⟨hx.1, hi⟩, Set.mem_iInter.mp hx.2 i⟩⟩

/-- Abstract anchor reflection. The common-hit premise is supplied by
    omega1-Lindelof compression in the written proof. -/
theorem prefixPositive {X I : Type*} {G : Set X → Prop}
    {S : Set X} {H : I → Set X}
    (hcover : S ⊆ ⋃ i, H i)
    (hhit : ∀ E : I → Set X, (∀ i, G (E i)) →
      (S ∩ (⋂ i, E i)).Nonempty) :
    ∃ i, ∀ D : Set X, G D → (S ∩ H i ∩ D).Nonempty := by
  classical
  by_contra hn
  have hbad : ∀ i : I, ∃ D : Set X, G D ∧ ¬ (S ∩ H i ∩ D).Nonempty := by
    intro i
    by_contra hi
    apply hn
    refine ⟨i, ?_⟩
    intro D hD
    by_contra hx
    exact hi ⟨D, hD, hx⟩
  choose E hE havoid using hbad
  obtain ⟨x, hx⟩ := hhit E hE
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (coveredWitness hcover hx)
  exact havoid i ⟨x, hi⟩

/-- Every complete accumulation point is retained by a closed tail cut. -/
theorem capTailCut {X : Type*} [TopologicalSpace X] {S T D : Set X}
    (hST : S ⊆ closure T) (hTD : T ⊆ D) (hD : IsClosed D) :
    S ⊆ D := by
  exact hST.trans (closure_minimal hTD hD)

#print axioms coveredWitness
#print axioms prefixPositive
#print axioms capTailCut
end M460CAPReflection
