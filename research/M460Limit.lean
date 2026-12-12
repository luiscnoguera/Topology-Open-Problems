import Mathlib
set_option warningAsError true
open Set
namespace M460Limit

/-- A point is closed in T1. No closure inclusion is supplied as a premise. -/
theorem successor_cut {X : Type*} [TopologicalSpace X] [T1Space X]
    (A D U : Set X) (x : X)
    (hprev : Disjoint (closure A) D) (hx : x ∈ U) :
    Disjoint (closure (insert x A)) (D \ U) := by
  have hi : insert x A = {x} ∪ A := by ext y; simp
  rw [hi, closure_union, closure_singleton]
  apply Set.disjoint_left.mpr
  intro y hy hd
  rcases hy with hy | hy
  · have he : y = x := Set.mem_singleton_iff.mp hy
    exact hd.2 (he.symm ▸ hx)
  · exact Set.disjoint_left.mp hprev hy hd.1

/-- The limit of the old cuts avoids every OLD prefix closure. -/
theorem old_prefixes_avoid {X I : Type*} [TopologicalSpace X]
    (A D : I → Set X) (h : ∀ i, Disjoint (closure (A i)) (D i)) :
    Disjoint (⋃ i, closure (A i)) (⋂ i, D i) := by
  apply Set.disjoint_left.mpr
  intro x hx hd
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  exact Set.disjoint_left.mp (h i) hi (mem_iInter.mp hd i)

/-- A cut that contains the actual tail and avoids the prefix closure
    recovers exactly the tail closure from the full closure. -/
theorem exact_tail_trace {X : Type*} [TopologicalSpace X]
    (A T D : Set X) (hD : IsClosed D)
    (hp : Disjoint (closure A) D) (ht : T ⊆ D) :
    closure (A ∪ T) ∩ D = closure T := by
  rw [closure_union]
  have ht' := closure_minimal ht hD
  ext x
  constructor
  · rintro ⟨h | h,hd⟩
    · exact False.elim (Set.disjoint_left.mp hp h hd)
    · exact h
  · intro h
    exact ⟨Or.inr h,ht' h⟩

/-- At a countable limit, the collision is EXACTLY the new closure
    points not already in a prefix closure. The condition hsplit
    records the genuine old prefix/tail cuts. -/
theorem exact_limit_collision {X I : Type*} [TopologicalSpace X]
    (A D : I → Set X) (hD : ∀ i, IsClosed (D i))
    (hcut : ∀ i, Disjoint (closure (A i)) (D i))
    (hsplit : ∀ i, (⋃ j, A j) ⊆ closure (A i) ∪ D i) :
    closure (⋃ i, A i) ∩ (⋂ i, D i) =
      closure (⋃ i, A i) \ (⋃ i, closure (A i)) := by
  classical
  ext x
  constructor
  · intro hx
    refine ⟨hx.1,?_⟩
    intro hu
    exact Set.disjoint_left.mp (old_prefixes_avoid A D hcut) hu hx.2
  · intro hx
    refine ⟨hx.1,mem_iInter.mpr ?_⟩
    intro i
    have h := closure_minimal (hsplit i) (isClosed_closure.union (hD i)) hx.1
    rcases h with h | h
    · exact False.elim (hx.2 (mem_iUnion.mpr ⟨i,h⟩))
    · exact h

/-- The only remaining test at a limit is the collision in the
    common retained closed set. -/
theorem repair_collision {X : Type*} (K D E : Set X)
    (h : Disjoint (K ∩ D) E) :
    Disjoint K (D ∩ E) :=
  Set.disjoint_left.mpr (fun _ hk hd => Set.disjoint_left.mp h ⟨hk,hd.1⟩ hd.2)

def TestHull {X : Type*} (G : Set (Set X)) (K : Set X) : Set X :=
  {p | ∀ D ∈ G, p ∈ D → (K ∩ D).Nonempty}

/-- Exact transport of a hull through a closed test. This is not an
    intersection rule for arbitrary positive subsets. -/
theorem hull_cut_exact {X : Type*} (G : Set (Set X)) (K D : Set X)
    (hG : ∀ A ∈ G, ∀ B ∈ G, A ∩ B ∈ G) (hD : D ∈ G) :
    TestHull G K ∩ D = TestHull G (K ∩ D) ∩ D := by
  ext p
  constructor
  · intro hp
    refine ⟨?_,hp.2⟩
    intro E hE hpE
    obtain ⟨x,hx⟩ := hp.1 (D ∩ E) (hG D hD E hE) ⟨hp.2,hpE⟩
    exact ⟨x,⟨hx.1,hx.2.1⟩,hx.2.2⟩
  · intro hp
    refine ⟨?_,hp.2⟩
    intro E hE hpE
    obtain ⟨x,hx⟩ := hp.1 E hE hpE
    exact ⟨x,hx.1.1,hx.2⟩

theorem hull_countable_cut_exact {X : Type*} (G : Set (Set X))
    (K : Set X) (D : ℕ → Set X)
    (hG : ∀ A ∈ G, ∀ B ∈ G, A ∩ B ∈ G)
    (hcount : ∀ D : ℕ → Set X, (∀ n, D n ∈ G) → (⋂ n, D n) ∈ G)
    (hD : ∀ n, D n ∈ G) :
    TestHull G K ∩ (⋂ n, D n) =
      TestHull G (K ∩ (⋂ n, D n)) ∩ (⋂ n, D n) :=
  hull_cut_exact G K _ hG (hcount D hD)

/-- If a cut avoids a dense witness set, its removed part has
    closure equal to the ENTIRE original closed core. -/
theorem dense_removed_closure {X : Type*} [TopologicalSpace X]
    (A L D : Set X) (hL : IsClosed L) (hdense : closure A = L)
    (hAD : Disjoint A D) :
    closure (L \ D) = L := by
  apply le_antisymm
  · exact closure_minimal diff_subset hL
  · rw [← hdense]
    apply closure_mono
    intro x hx
    exact ⟨hdense ▸ subset_closure hx,fun hd => Set.disjoint_left.mp hAD hx hd⟩

/-- A finite-stage control with a missing limit boundary.
    The proof itself is on sets, with no topology axiom hidden. -/
theorem boundary_repair_iff {X : Type*} (G : Set (Set X)) (K D : Set X)
    (hG : ∀ A ∈ G, ∀ B ∈ G, A ∩ B ∈ G) (hD : D ∈ G) :
    (∃ E ∈ G, Disjoint (K ∩ D) E) ↔
      ∃ E ∈ G, E ⊆ D ∧ Disjoint K E := by
  constructor
  · rintro ⟨E,hE,he⟩
    exact ⟨D ∩ E,hG D hD E hE,inter_subset_left,repair_collision K D E he⟩
  · rintro ⟨E,hE,_,he⟩
    exact ⟨E,hE,he.mono inter_subset_left le_rfl⟩

/-- The closed-test hull commutes with countable UNIONS of arbitrary
    subsets. No model membership of the subsets is needed. -/
theorem hull_countable_union {X : Type*} (G : Set (Set X))
    (A : ℕ → Set X)
    (hcount : ∀ D : ℕ → Set X, (∀ n, D n ∈ G) → (⋂ n, D n) ∈ G) :
    TestHull G (⋃ n, A n) = ⋃ n, TestHull G (A n) := by
  classical
  ext p
  constructor
  · intro hp
    by_contra hn
    have hw : ∀ n, ∃ D ∈ G, p ∈ D ∧ ¬ (A n ∩ D).Nonempty := by
      intro n
      have hnot : p ∉ TestHull G (A n) :=
        fun h => hn (mem_iUnion.mpr ⟨n,h⟩)
      by_contra hnone
      apply hnot
      intro D hD hpD
      by_contra hne
      exact hnone ⟨D,hD,hpD,hne⟩
    choose D hD hpD hne using hw
    obtain ⟨x,hx⟩ := hp (⋂ n, D n) (hcount D hD)
      (mem_iInter.mpr hpD)
    obtain ⟨n,hxn⟩ := mem_iUnion.mp hx.1
    exact hne n ⟨x,hxn,mem_iInter.mp hx.2 n⟩
  · intro hp
    obtain ⟨n,hn⟩ := mem_iUnion.mp hp
    intro D hD hpD
    obtain ⟨x,hx⟩ := hn D hD hpD
    exact ⟨x,mem_iUnion.mpr ⟨n,hx.1⟩,hx.2⟩

/-- A model-set parameter allows recovery of a model point for each
    closed-test witness. We assume the explicit reflecting property,
    not elementarity of arbitrary external sets. -/
theorem hull_reflected_trace {X : Type*} (G : Set (Set X))
    (A Y : Set X)
    (hreflect : ∀ D ∈ G, (A ∩ D).Nonempty →
      ((A ∩ Y) ∩ D).Nonempty) :
    TestHull G A = TestHull G (A ∩ Y) := by
  ext p
  constructor
  · intro hp D hD hpd
    exact hreflect D hD (hp D hD hpd)
  · intro hp D hD hpd
    obtain ⟨x,hx⟩ := hp D hD hpd
    exact ⟨x,hx.1.1,hx.2⟩

/-- A retained closed test cannot meet the hull of an excluded piece. -/
theorem hull_avoids_test {X : Type*} (G : Set (Set X))
    (A D : Set X) (hD : D ∈ G) (h : Disjoint A D) :
    Disjoint (TestHull G A) D := by
  apply Set.disjoint_left.mpr
  intro p hp hpd
  obtain ⟨x,hx⟩ := hp D hD hpd
  exact Set.disjoint_left.mp h hx.1 hx.2

end M460Limit
#print axioms M460Limit.successor_cut
#print axioms M460Limit.old_prefixes_avoid
#print axioms M460Limit.exact_tail_trace
#print axioms M460Limit.exact_limit_collision
#print axioms M460Limit.repair_collision
#print axioms M460Limit.hull_cut_exact
#print axioms M460Limit.hull_countable_cut_exact
#print axioms M460Limit.dense_removed_closure
#print axioms M460Limit.boundary_repair_iff

#print axioms M460Limit.hull_countable_union
#print axioms M460Limit.hull_reflected_trace
#print axioms M460Limit.hull_avoids_test
