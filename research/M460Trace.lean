import Mathlib
open Set

/-- Reflection applies to the two model closed sets, even when U and Y are external. -/
theorem reflectedTailCut {X : Type*} [TopologicalSpace X] {A B D U Y : Set X}
    (reflects : (closure A ∩ D).Nonempty → (closure A ∩ D ∩ Y).Nonempty)
    (hD : IsClosed D) (hB : B ⊆ D) (htrace : D ∩ Y ⊆ U)
    (ho : IsOpen U) (ha : Disjoint U A) :
    Disjoint (closure A) (closure B) := by
  refine Set.disjoint_left.mpr ?_
  intro x hx hy
  obtain ⟨y, ⟨hya, hyd⟩, hyy⟩ := reflects ⟨x,hx,closure_minimal hB hD hy⟩
  exact Set.disjoint_left.mp (Disjoint.closure_right ha ho) (htrace ⟨hyd,hyy⟩) hya

/-- The exceptional part only needs to admit a further cut. -/
theorem cutOutsideExceptions {X : Type*} [TopologicalSpace X] {A B D E U Y S : Set X}
    (reflects : (closure A ∩ (D ∩ E)).Nonempty → (closure A ∩ (D ∩ E) ∩ Y).Nonempty)
    (hD : IsClosed D) (hE : IsClosed E) (hB : B ⊆ D ∩ E)
    (htrace : (D ∩ Y) \ S ⊆ U) (he : Disjoint E S)
    (ho : IsOpen U) (ha : Disjoint U A) :
    Disjoint (closure A) (closure B) := by
  apply reflectedTailCut reflects (hD.inter hE) hB _ ho ha
  rintro x ⟨⟨hd,hx⟩,hy⟩
  exact htrace ⟨⟨hd,hy⟩,Set.disjoint_left.mp he hx⟩

#print axioms reflectedTailCut
#print axioms cutOutsideExceptions
