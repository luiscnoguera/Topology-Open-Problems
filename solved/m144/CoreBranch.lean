import Mathlib
open Set
namespace AbsoluteFiniteCore

theorem fip_point {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (F : ℕ → Set X) (hclosed : ∀ n, IsClosed (F n))
    (hfinite : ∀ t : Finset ℕ, (⋂ i ∈ t, F i).Nonempty) :
    (⋂ i, F i).Nonempty := by
  classical
  by_contra hn
  have hcover : (univ : Set X) ⊆ ⋃ i, (F i)ᶜ := by
    intro x _
    by_contra hh
    apply hn
    refine ⟨x, mem_iInter.mpr ?_⟩
    intro i
    by_contra h
    exact hh (mem_iUnion.mpr ⟨i,h⟩)
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover
    (fun i => (F i)ᶜ) (fun i => (hclosed i).isOpen_compl) hcover
  obtain ⟨x,hx⟩ := hfinite t
  obtain ⟨i,hi⟩ := mem_iUnion.mp (ht (mem_univ x))
  obtain ⟨hit,hix⟩ := mem_iUnion.mp hi
  exact hix (mem_iInter.mp (mem_iInter.mp hx i) hit)

theorem branch_infinite_core {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (C B A : ℕ → Set X) (P : ℕ → Prop)
    (hC : ∀ n, IsClosed (C n)) (hB : ∀ n, IsClosed (B n))
    (hAc : ∀ n, IsClosed (A n))
    (hneg : ∀ n, ¬ P n → Disjoint (B n) (C n))
    (hdisj : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (hbf : ∀ t : Finset ℕ, (⋂ i ∈ t, B i).Nonempty)
    (haf : ∀ i (t : Finset ℕ), ∃ y, y ∈ A i ∧ ∀ n ∈ t, P n → y ∈ C n) :
    ∃ x : X, {z | ∀ n, x ∈ C n → z ∈ C n}.Infinite := by
  classical
  obtain ⟨x,hx⟩ := fip_point B hB hbf
  let G : ℕ → Set X := fun n => if P n then C n else univ
  have hG : ∀ n, IsClosed (G n) := by
    intro n
    by_cases h : P n
    · simpa [G,h] using hC n
    · simp [G,h]
  have hY : ∀ i, ∃ y, y ∈ A i ∧ ∀ n, P n → y ∈ C n := by
    intro i
    have hf : ∀ t : Finset ℕ, (⋂ n ∈ t, A i ∩ G n).Nonempty := by
      intro t
      obtain ⟨y,hy,h⟩ := haf i t
      refine ⟨y,mem_iInter.mpr ?_⟩
      intro n
      refine mem_iInter.mpr (fun hn => ⟨hy,?_⟩)
      by_cases hp : P n
      · simpa [G,hp] using h n hn hp
      · simp [G,hp]
    obtain ⟨y,hy⟩ := fip_point (fun n => A i ∩ G n)
      (fun n => (hAc i).inter (hG n)) hf
    refine ⟨y,(mem_iInter.mp hy 0).1,?_⟩
    intro n hn
    simpa [G,hn] using (mem_iInter.mp hy n).2
  choose y hy using hY
  have hi : Function.Injective y := by
    intro i j hij
    by_contra hne
    exact Set.disjoint_left.mp (hdisj i j hne) (hy i).1
      (by rw [hij]; exact (hy j).1)
  refine ⟨x,(Set.infinite_range_of_injective hi).mono ?_⟩
  rintro z ⟨i,rfl⟩
  intro n hn
  have hp : P n := by
    by_contra hnp
    exact Set.disjoint_left.mp (hneg n hnp) (mem_iInter.mp hx n) hn
  exact (hy i).2 n hp

#print axioms fip_point
#print axioms branch_infinite_core
end AbsoluteFiniteCore
