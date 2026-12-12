import Mathlib
set_option warningAsError true
open Set
namespace M460External

theorem open_avoids_closure {X : Type*} [TopologicalSpace X]
    (U V : Set X) (hU : IsOpen U) (h : Disjoint U V) :
    Disjoint U (closure V) :=
  Disjoint.closure_right h hU

theorem prefix_tail {X : Type*} [TopologicalSpace X]
    (A B U D : Set X) (hD : IsClosed D)
    (hp : closure A ⊆ U) (ht : B ⊆ D) (hd : Disjoint U D) :
    Disjoint (closure A) (closure B) :=
  hd.mono hp (closure_minimal ht hD)

theorem closure_small_cover {X : Type*} [TopologicalSpace X]
    (A Z : Set X) (G : Set (Set X))
    (hclosed : ∀ D ∈ G, IsClosed D)
    (hsmall : ∃ D ∈ G, Disjoint (closure A ∩ Z) D) :
    ∃ U : Set X, IsOpen U ∧ closure A ∩ Z ⊆ U ∧
      ∃ D ∈ G, Disjoint (U ∩ Z) D := by
  obtain ⟨D,hD,hd⟩ := hsmall
  refine ⟨Dᶜ,(hclosed D hD).isOpen_compl,?_,D,hD,?_⟩
  · intro x hx hxD
    exact Set.disjoint_left.mp hd hx hxD
  · exact Set.disjoint_left.mpr (fun _ hx h => hx.1 h)

def Positive {X : Type*} (G : Set (Set X)) (A : Set X) : Prop :=
  ∀ D ∈ G, (A ∩ D).Nonempty

theorem positive_inter_generator {X : Type*} (G : Set (Set X))
    (hinter : ∀ D ∈ G, ∀ E ∈ G, D ∩ E ∈ G)
    (A D : Set X) (hA : Positive G A) (hD : D ∈ G) :
    Positive G (A ∩ D) := by
  intro E hE
  obtain ⟨x,hx⟩ := hA (D ∩ E) (hinter D hD E hE)
  exact ⟨x,⟨hx.1,hx.2.1⟩,hx.2.2⟩

theorem positive_restriction_countable {X : Type*} (G : Set (Set X))
    (hcount : ∀ D : ℕ → Set X, (∀ n, D n ∈ G) → (⋂ n, D n) ∈ G)
    (A : Set X) (hA : Positive G A)
    (D : ℕ → Set X) (hD : ∀ n, D n ∈ G) :
    (A ∩ ⋂ n, D n).Nonempty :=
  hA _ (hcount D hD)

theorem countable_union_small {X : Type*} (G : Set (Set X))
    (hcount : ∀ D : ℕ → Set X, (∀ n, D n ∈ G) → (⋂ n, D n) ∈ G)
    (A : ℕ → Set X) (hA : ∀ n, ∃ D ∈ G, Disjoint (A n) D) :
    ∃ D ∈ G, Disjoint (⋃ n, A n) D := by
  classical
  choose D hD hd using hA
  refine ⟨⋂ n, D n,hcount D hD,?_⟩
  apply Set.disjoint_left.mpr
  intro x hx h
  obtain ⟨n,hn⟩ := mem_iUnion.mp hx
  exact Set.disjoint_left.mp (hd n) hn (mem_iInter.mp h n)

theorem positive_closed_split_or_collision {X : Type*} [TopologicalSpace X]
    (G : Set (Set X)) (hinter : ∀ D ∈ G, ∀ E ∈ G, D ∩ E ∈ G)
    (hclosed : ∀ D ∈ G, IsClosed D)
    (C E : Set X) (hC : IsClosed C) (hE : IsClosed E)
    (hpC : Positive G C) (hpE : Positive G E) :
    Positive G (C ∩ E) ∨
      ∃ C' E' : Set X, IsClosed C' ∧ IsClosed E' ∧
        C' ⊆ C ∧ E' ⊆ E ∧ Positive G C' ∧ Positive G E' ∧ Disjoint C' E' := by
  classical
  by_cases hp : Positive G (C ∩ E)
  · exact Or.inl hp
  · right
    unfold Positive at hp
    push_neg at hp
    obtain ⟨D,hD,hd⟩ := hp
    refine ⟨C ∩ D,E ∩ D,hC.inter (hclosed D hD),hE.inter (hclosed D hD),
      inter_subset_left,inter_subset_left,
      positive_inter_generator G hinter C D hpC hD,
      positive_inter_generator G hinter E D hpE hD,?_⟩
    apply Set.disjoint_left.mpr
    intro x hx hy
    have hmem : x ∈ (C ∩ E) ∩ D := ⟨⟨hx.1,hy.1⟩,hx.2⟩
    rw [hd] at hmem
    exact hmem

theorem closed_code_collision {X Y : Type*} (G : Set (Set X))
    (hcount : ∀ D : ℕ → Set X, (∀ n, D n ∈ G) → (⋂ n, D n) ∈ G)
    (A : Set X) (hA : Positive G A) (f : X → Y)
    (v : Y) (D : ℕ → Set X) (hD : ∀ n, D n ∈ G)
    (hcode : ∀ x ∈ A, x ∈ (⋂ n, D n) → f x = v) :
    ∃ x ∈ A, f x = v := by
  obtain ⟨x,hx,hd⟩ := positive_restriction_countable G hcount A hA D hD
  exact ⟨x,hx,hcode x hx hd⟩

end M460External
#print axioms M460External.open_avoids_closure
#print axioms M460External.prefix_tail
#print axioms M460External.closure_small_cover
#print axioms M460External.positive_inter_generator
#print axioms M460External.positive_restriction_countable
#print axioms M460External.countable_union_small
#print axioms M460External.positive_closed_split_or_collision
#print axioms M460External.closed_code_collision
