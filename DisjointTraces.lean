import Mathlib

/-! Abstract finite-trace allocation; the combinatorial mechanism in
Tsaban, A solution of the D-space Problem (2026), Lemma 2.2.
Only this auxiliary lemma is formalized, not the diamond construction. -/
namespace DisjointTraces
open Set
set_option autoImplicit false
set_option warningAsError true
universe u
variable {A : Type u} [DecidableEq A]

/-- Each task offers arbitrarily late pairwise disjoint finite blocks,
all avoiding a prescribed protected set. -/
omit [DecidableEq A] in
theorem fresh_block (F : ℕ → Finset A)
    (hd : ∀ i j : ℕ, i ≠ j → Disjoint (F i) (F j))
    (K : Finset A) : ∃ n, Disjoint (F n) K := by
  classical
  by_contra h
  push_neg at h
  have hw (n : ℕ) : ∃ x : K, x.val ∈ F n := by
    by_contra hn
    apply h n
    apply Finset.disjoint_left.mpr
    intro x hx hxK
    exact hn ⟨⟨x,hxK⟩,hx⟩
  choose f hf using hw
  have hi : Function.Injective f := by
    intro i j he
    by_contra hn
    exact Finset.disjoint_left.mp (hd i j hn) (hf i) (by rw [he]; exact hf j)
  haveI : Finite ℕ := Finite.of_injective f hi
  exact not_finite ℕ

/-- Scheduling can be arbitrary; every request receives a block and
the selected blocks are pairwise disjoint. -/
theorem allocate (F : ℕ → ℕ → Finset A)
    (hd : ∀ r i j : ℕ, i ≠ j → Disjoint (F r i) (F r j))
    (request : ℕ → ℕ) :
    ∃ g : ℕ → ℕ, ∀ i j : ℕ, i < j →
      Disjoint (F (request i) (g i)) (F (request j) (g j)) := by
  classical
  let pick (n : ℕ) (K : Finset A) := Classical.choose (fresh_block (F (request n)) (hd _) K)
  have hp (n : ℕ) (K : Finset A) : Disjoint (F (request n) (pick n K)) K :=
    Classical.choose_spec (fresh_block (F (request n)) (hd _) K)
  let K : ℕ → Finset A := Nat.rec ∅ (fun n s => s ∪ F (request n) (pick n s))
  let g : ℕ → ℕ := fun n => pick n (K n)
  have hK (n : ℕ) : K (n+1) = K n ∪ F (request n) (g n) := rfl
  have hs (i j : ℕ) (hij : i < j) : F (request i) (g i) ⊆ K j := by
    induction j with
    | zero => omega
    | succ j ih =>
      rw [hK]
      by_cases he : i=j
      · subst i
        exact Finset.subset_union_right
      · exact (ih (by omega)).trans Finset.subset_union_left
  refine ⟨g,?_⟩
  intro i j hij
  exact (hp j (K j)).symm.mono_left (hs i j hij)

/-- A single global subset realizes every prescribed trace on its
allocated block, while containing the protected set I. -/
theorem realize_traces (F : ℕ → ℕ → Finset A)
    (hd : ∀ r i j : ℕ, i ≠ j → Disjoint (F r i) (F r j))
    (I : Set A) (hI : ∀ r m, Disjoint (↑(F r m) : Set A) I)
    (request : ℕ → ℕ) (pattern : ℕ → ℕ → Set A) :
    ∃ g : ℕ → ℕ, ∃ X : Set A, I ⊆ X ∧
      ∀ n, X ∩ (↑(F (request n) (g n)) : Set A) =
        pattern n (g n) ∩ (↑(F (request n) (g n)) : Set A) := by
  obtain ⟨g,hg⟩ := allocate F hd request
  let S (n : ℕ) : Set A := ↑(F (request n) (g n))
  let X := I ∪ ⋃ n : ℕ, pattern n (g n) ∩ S n
  refine ⟨g,X,subset_union_left,?_⟩
  intro n
  ext x
  constructor
  · rintro ⟨hx,hxn⟩
    refine ⟨?_,hxn⟩
    rcases hx with hx | hx
    · exact False.elim (Set.disjoint_left.mp (hI (request n) (g n)) hxn hx)
    · obtain ⟨m,hm⟩ := mem_iUnion.mp hx
      by_cases he : m=n
      · subst m
        exact hm.1
      · exfalso
        rcases lt_or_gt_of_ne he with h | h
        · exact Finset.disjoint_left.mp (hg m n h) hm.2 hxn
        · exact Finset.disjoint_left.mp (hg n m h) hxn hm.2
  · rintro ⟨hp',hx⟩
    exact ⟨Or.inr (mem_iUnion.mpr ⟨n,hp',hx⟩),hx⟩

#print axioms fresh_block
#print axioms allocate
#print axioms realize_traces
end DisjointTraces
