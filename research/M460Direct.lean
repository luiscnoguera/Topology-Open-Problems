import Mathlib
set_option warningAsError true
open Set
namespace M460Direct

theorem residual_cover {X I : Type*} (L P : Set X) (D : I → Set X)
    (h : L ∩ (⋂ i, D i) ⊆ P) :
    L \ P ⊆ ⋃ i, (D i)ᶜ := by
  classical
  intro x hx
  by_contra hn
  have hD : x ∈ ⋂ i, D i := mem_iInter.mpr (fun i => by
    by_contra hi
    exact hn (mem_iUnion.mpr ⟨i,hi⟩))
  exact hx.2 (h ⟨hx.1,hD⟩)

theorem cut_countable {X I : Type*} (C : Set X) (D : I → Set X)
    (s : Set I) (h : C ⊆ ⋃ i ∈ s, (D i)ᶜ) :
    C ∩ (⋂ i ∈ s, D i) = ∅ := by
  apply Set.eq_empty_iff_forall_not_mem.mpr
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp (h hx.1)
  obtain ⟨his,hn⟩ := mem_iUnion.mp hi
  exact hn (mem_iInter.mp (mem_iInter.mp hx.2 i) his)

theorem closure_boundary {X : Type*} [TopologicalSpace X]
    (U : Set X) (hU : IsOpen U) : IsClosed (closure U \ U) :=
  IsClosed.sdiff isClosed_closure hU

theorem prefix_tail_cut {X : Type*} [TopologicalSpace X]
    (A T U D : Set X) (hA : closure A ⊆ U) (hT : T ⊆ D)
    (hD : IsClosed D) (hdis : Disjoint U D) :
    Disjoint (closure A) (closure T) :=
  hdis.mono hA (closure_minimal hT hD)

/-- One model cut can combine the removed internal and external pieces. -/
theorem combined_cut {X : Type*} (p : X) (D U V : Set X)
    (hp : p ∈ D) (hu : p ∉ U) (hv : p ∉ V) :
    p ∈ D \ (U ∪ V) ∧ Disjoint (D \ (U ∪ V)) U ∧
      Disjoint (D \ (U ∪ V)) V := by
  refine ⟨⟨hp,?_⟩,?_,?_⟩
  · rintro (h | h)
    · exact hu h
    · exact hv h
  · exact Set.disjoint_left.mpr (fun _ hx h => hx.2 (Or.inl h))
  · exact Set.disjoint_left.mpr (fun _ hx h => hx.2 (Or.inr h))

/-- Internal smallness of an open piece does not permit its closure
    to be discarded. If that closure is positive, the boundary is positive. -/
theorem positive_boundary {X : Type*} [TopologicalSpace X]
    (G : Set (Set X)) (U : Set X)
    (hinter : ∀ D ∈ G, ∀ E ∈ G, D ∩ E ∈ G)
    (hsmall : ∃ D ∈ G, Disjoint U D)
    (hpositive : ∀ D ∈ G, (closure U ∩ D).Nonempty) :
    ∀ D ∈ G, ((closure U \ U) ∩ D).Nonempty := by
  obtain ⟨E,hE,he⟩ := hsmall
  intro D hD
  obtain ⟨x,hx⟩ := hpositive (D ∩ E) (hinter D hD E hE)
  exact ⟨x,⟨hx.1,fun hu => Set.disjoint_left.mp he hu hx.2.2⟩,hx.2.1⟩

/-- The closure of witnesses in the complement of a closed core has
    no interior there relative to their own closure. -/
theorem outside_dense_collision {X : Type*} [TopologicalSpace X]
    (A L O : Set X) (hA : Disjoint A L) (hO : IsOpen O)
    (hsub : O ∩ closure A ⊆ L) :
    O ∩ closure A = ∅ := by
  have hd : Disjoint O A := Set.disjoint_left.mpr (fun x ho ha =>
    Set.disjoint_left.mp hA ha (hsub ⟨ho,subset_closure ha⟩))
  exact (hd.closure_right hO).inter_eq

/-- A closure of a bounded block reaching the common closed tail is
    the precise obstruction to calling a right-separated sequence free. -/
theorem bounded_collision {X I : Type*} [TopologicalSpace X]
    (A : Set X) (D : I → Set X) (r : X)
    (hr : r ∈ closure A) (hd : r ∈ ⋂ i, D i) :
    ∀ i, (closure A ∩ D i).Nonempty :=
  fun i => ⟨r,hr,mem_iInter.mp hd i⟩

/-- Compression on an actual family of closed envelopes recovers a
    common point. No assertion of an uncountable intersection of the
    original (nonclosed) reservoir sets is made. -/
theorem envelope_common_hit {X I : Type*} [TopologicalSpace X]
    (R : I → Set X) (D : Set X)
    (hcompress : D ⊆ ⋃ i, (closure (R i))ᶜ →
      ∃ s : Set I, s.Countable ∧ D ⊆ ⋃ i ∈ s, (closure (R i))ᶜ)
    (hcount : ∀ s : Set I, s.Countable →
      (D ∩ ⋂ i ∈ s, R i).Nonempty) :
    (D ∩ ⋂ i, closure (R i)).Nonempty := by
  classical
  by_contra hn
  have h := residual_cover D (∅ : Set X) (fun i => closure (R i))
    (fun x hx => by
      have hem := Set.not_nonempty_iff_eq_empty.mp hn
      rw [hem] at hx
      exact hx)
  have hcov : D ⊆ ⋃ i, (closure (R i))ᶜ := by
    intro x hx
    exact h ⟨hx,by simp⟩
  obtain ⟨s,hs,hcover⟩ := hcompress hcov
  obtain ⟨x,hx,hall⟩ := hcount s hs
  have hclosed : x ∈ ⋂ i ∈ s, closure (R i) :=
    mem_iInter.mpr (fun i => mem_iInter.mpr (fun hi =>
      subset_closure (mem_iInter.mp (mem_iInter.mp hall i) hi)))
  have hem := cut_countable D (fun i => closure (R i)) s hcover
  have hmem : x ∈ D ∩ (⋂ i ∈ s, closure (R i)) := ⟨hx,hclosed⟩
  rw [hem] at hmem
  exact hmem

end M460Direct
#print axioms M460Direct.residual_cover
#print axioms M460Direct.cut_countable
#print axioms M460Direct.closure_boundary
#print axioms M460Direct.prefix_tail_cut
#print axioms M460Direct.combined_cut
#print axioms M460Direct.positive_boundary
#print axioms M460Direct.outside_dense_collision
#print axioms M460Direct.bounded_collision

#print axioms M460Direct.envelope_common_hit
