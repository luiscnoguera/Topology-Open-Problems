import Mathlib

namespace ClopenPartitionRecovery
open Set
variable {X : Type*}

/-- Finite initial union of an ordered cover. -/
def prior (U : ℕ → Set X) : ℕ → Set X
  | 0 => ∅
  | n+1 => prior U n ∪ U n

theorem mem_prior (U : ℕ → Set X) (n : ℕ) (x : X) :
    x ∈ prior U n ↔ ∃ k < n, x ∈ U k := by
  induction n with
  | zero => simp [prior]
  | succ n ih =>
    change x ∈ prior U n ∪ U n ↔ ∃ k < n+1, x ∈ U k
    rw [mem_union, ih]
    constructor
    · rintro (⟨k, hk, hx⟩ | hx)
      · exact ⟨k, by omega, hx⟩
      · exact ⟨n, by omega, hx⟩
    · rintro ⟨k, hk, hx⟩
      by_cases he : k = n
      · exact Or.inr (he ▸ hx)
      · exact Or.inl ⟨k, by omega, hx⟩

/-- Assign each point to its first cover member. -/
def cell (U : ℕ → Set X) (n : ℕ) : Set X :=
  U n \ prior U n

theorem cell_refines (U : ℕ → Set X) (n : ℕ) :
    cell U n ⊆ U n := fun _ hx => hx.1

theorem cells_disjoint (U : ℕ → Set X) {i j : ℕ} (hne : i ≠ j) :
    Disjoint (cell U i) (cell U j) := by
  rw [Set.disjoint_left]
  intro x hi hj
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hj.2 ((mem_prior U j x).2 ⟨i, hlt, hi.1⟩)
  · exact hi.2 ((mem_prior U i x).2 ⟨j, hgt, hj.1⟩)

theorem cells_cover (U : ℕ → Set X) (h : ∀ x, ∃ n, x ∈ U n) :
    (⋃ n, cell U n) = univ := by
  classical
  apply eq_univ_of_forall
  intro x
  refine mem_iUnion.mpr ⟨Nat.find (h x), Nat.find_spec (h x), ?_⟩
  intro hp
  obtain ⟨k, hk, hx⟩ := (mem_prior U _ x).1 hp
  exact (Nat.find_min (h x) hk) hx

variable [TopologicalSpace X]

theorem prior_clopen (U : ℕ → Set X)
    (h : ∀ n, IsOpen (U n) ∧ IsClosed (U n)) (n : ℕ) :
    IsOpen (prior U n) ∧ IsClosed (prior U n) := by
  induction n with
  | zero => exact ⟨isOpen_empty, isClosed_empty⟩
  | succ n ih =>
    exact ⟨ih.1.union (h n).1, ih.2.union (h n).2⟩

theorem cell_clopen (U : ℕ → Set X)
    (h : ∀ n, IsOpen (U n) ∧ IsClosed (U n)) (n : ℕ) :
    IsOpen (cell U n) ∧ IsClosed (cell U n) := by
  exact ⟨(h n).1.inter (prior_clopen U h n).2.isOpen_compl,
    (h n).2.inter (prior_clopen U h n).1.isClosed_compl⟩

/-- Any closed discrete index set captured in a coordinate point
misses the union of its negative-coordinate neighborhoods. -/
theorem omission {I : Type*} (points : Set (Set I)) (D : Set I)
    (h : ∃ y ∈ points, D ⊆ y) :
    ∃ y ∈ points, ∀ i ∈ D, y ∉ {z : Set I | i ∉ z} := by
  obtain ⟨y, hy, hD⟩ := h
  exact ⟨y, hy, fun i hi hn => hn (hD hi)⟩

#print axioms mem_prior
#print axioms cell_refines
#print axioms cells_disjoint
#print axioms cells_cover
#print axioms prior_clopen
#print axioms cell_clopen
#print axioms omission
end ClopenPartitionRecovery
