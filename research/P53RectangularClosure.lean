import P56P57Certificates

namespace DirectSplitting
open Set Topology TopologicalSpace TestSpaceCertificates
universe u
variable {M : Type u} (S : RectSpec M)

def Natural : TopologicalSpace M := Greatest S (univ : Set (Labelled M))

def DirectOpen (U : Set M) : Prop :=
  ∀ f ∈ U, ∀ p : S.Test f → Set M,
    (∀ i, p i ∈ S.allowed f i ∧ f ∈ p i) →
    ∃ L : List (S.Test f), ∀ g : M, (∀ i ∈ L, g ∈ p i) → g ∈ U

theorem closed_test (B : Set M) : (Natural S).IsOpen Bᶜ ↔ D S B ⊆ B := by
  rw [← universal_step_eq_D S B]
  exact (step_closed_iff S (univ : Set (Labelled M)) B).symm

theorem open_test (U : Set M) : (Natural S).IsOpen U ↔ DirectOpen S U := by
  classical
  have h : (Natural S).IsOpen U ↔ D S Uᶜ ⊆ Uᶜ := by
    simpa only [compl_compl] using closed_test S Uᶜ
  rw [h]
  constructor
  · intro h f hf p hp
    by_contra hn
    have hfip : FIP Uᶜ p := by
      intro L
      by_contra hbad
      apply hn
      refine ⟨L, ?_⟩
      intro g hg
      by_contra hgu
      exact hbad ⟨g,hgu,hg⟩
    exact (h (show f ∈ D S Uᶜ from ⟨p,hp,hfip⟩)) hf
  · intro h f hf
    by_contra hn
    have hU : f ∈ U := by
      simpa only [mem_compl_iff, not_not] using hn
    rcases hf with ⟨p,hp,hfip⟩
    obtain ⟨L,hL⟩ := h f hU p hp
    obtain ⟨g,hg,hgood⟩ := hfip L
    exact hg (hL g hgood)

theorem closure_formula (B : Set M) :
    @closure M (Natural S) B = Sat (D S) B := by
  letI : TopologicalSpace M := Natural S
  change closure B = Sat (D S) B
  apply Subset.antisymm
  · have hm : Monotone (D S) := by
      intro A C h
      rw [← universal_step_eq_D S A, ← universal_step_eq_D S C]
      exact step_mono S (univ : Set (Labelled M)) h
    have hc : IsClosed (Sat (D S) B) := by
      change (Natural S).IsOpen (Sat (D S) B)ᶜ
      exact (closed_test S _).mpr (sat_prefixed _ hm B)
    exact closure_minimal (sat_contains _ B) hc
  · apply sat_least _ subset_closure
    exact (closed_test S (closure B)).mp isClosed_closure.isOpen_compl

theorem P53_book (Y Z : Type u) [TopologicalSpace Y] [TopologicalSpace Z]
    (U : Set C(Y,Z)) :
    (Natural (Concrete Y Z)).IsOpen U ↔ DirectOpen (Concrete Y Z) U :=
  open_test (Concrete Y Z) U

theorem P53_greatest (Y Z : Type u) [TopologicalSpace Y] [TopologicalSpace Z]
    (t : TopologicalSpace C(Y,Z)) :
    BookSplits Y Z (univ : Set (Labelled C(Y,Z))) t ↔
      ∀ U, t.IsOpen U → DirectOpen (Concrete Y Z) U := by
  rw [book_splits_iff, splits_greatest_iff]
  constructor
  · intro h U hu
    exact (open_test (Concrete Y Z) U).mp (h U hu)
  · intro h U hu
    exact (open_test (Concrete Y Z) U).mpr (h U hu)

#print axioms closed_test
#print axioms open_test
#print axioms closure_formula
#print axioms P53_book
#print axioms P53_greatest
end DirectSplitting
