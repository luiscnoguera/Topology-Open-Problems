import Mathlib

open Set

namespace RamseyComplement

/-- Selecting a strict increase on an approximating function also kills
the nonincreasing condition for the original function. -/
theorem recover_strict_increase {a b c d e r : ℝ}
    (ha : |a-c| < e/8) (hb : |b-d| < e/8)
    (hr : e/2 < r) (h : r < d-c) : a < b := by
  have h₁ := (abs_lt.mp ha).2
  have h₂ := (abs_lt.mp hb).1
  have he := abs_nonneg (a-c)
  linarith

theorem preserve_violation {a b c d e : ℝ}
    (ha : |a-c| < e/8) (hb : |b-d| < e/8)
    (h : e ≤ b-a) : 3*e/4 < d-c := by
  have h₁ := (abs_lt.mp ha).1
  have h₂ := (abs_lt.mp hb).2
  linarith

/-- A matching, including the diagonal, is a preorder. -/
theorem matching_transitive {X : Type*} (E : Set (X × X))
    (hn : ∀ x y z : X, (x,y) ∈ E → (y,z) ∈ E → False) :
    ∀ x y z : X, (x=y ∨ (x,y) ∈ E) →
      (y=z ∨ (y,z) ∈ E) → (x=z ∨ (x,z) ∈ E) := by
  intro x y z h₁ h₂
  rcases h₁ with h | h
  · subst y
    exact h₂
  rcases h₂ with h' | h'
  · subst z
    exact Or.inr h
  · exact False.elim (hn _ _ _ h h')

/-- Reserved matching edges encode a filter without confusing them
with the fixed witness edges or diagonal. -/
theorem reserve_decode {A : Type*} (D E P B : Set A)
    (hD : Disjoint D P) (hE : Disjoint E P) (hB : B ⊆ P) :
    (D ∪ E ∪ B) ∩ P = B := by
  ext x
  constructor
  · intro hx
    rcases hx.1 with h | h
    · rcases h with h | h
      · exact False.elim (Set.disjoint_left.mp hD h hx.2)
      · exact False.elim (Set.disjoint_left.mp hE h hx.2)
    · exact h
  · intro hx
    exact ⟨Or.inr hx,hB hx⟩

/-- Adjacent sign runs can be separated using inequalities on
the first pair and the second pair, with no bound on run length. -/
theorem opposite_runs {X : Type*} [LinearOrder X] {a b c d e f : X}
    (h₁ : a < b) (h₂ : b < f) (h₃ : c < e) (h₄ : e < d) :
    a < f ∧ c < d := ⟨h₁.trans h₂,h₃.trans h₄⟩

/-- A finite family of nonempty closed subsets of a finite rule system
has disjoint minimal members (if their intersection is nonempty). -/
theorem minimal_disjoint {X : Type*} (P : Set X → Prop)
    (hinter : ∀ A B, P A → P B → P (A ∩ B))
    (A B : Set X) (hA : P A) (hB : P B)
    (minA : ∀ C, P C → C.Nonempty → C ⊆ A → A ⊆ C)
    (minB : ∀ C, P C → C.Nonempty → C ⊆ B → B ⊆ C)
    (h : A ≠ B) : Disjoint A B := by
  rw [Set.disjoint_left]
  intro x hx hy
  have hn : (A ∩ B).Nonempty := ⟨x,hx,hy⟩
  have hp := hinter A B hA hB
  have ha := minA _ hp hn Set.inter_subset_left
  have hb := minB _ hp hn Set.inter_subset_right
  apply h
  exact Set.Subset.antisymm (fun _ hz => (ha hz).2) (fun _ hz => (hb hz).1)

#print axioms recover_strict_increase
#print axioms preserve_violation
#print axioms matching_transitive
#print axioms reserve_decode
#print axioms opposite_runs
#print axioms minimal_disjoint

end RamseyComplement
