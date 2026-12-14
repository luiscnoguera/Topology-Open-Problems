import Mathlib
open Set Topology

noncomputable def squareChart (u v : ℝ) : ℝ × ℝ :=
  (u - min u v / 2, v - min u v / 2)

theorem chartInverse (u v : ℝ) :
    (let p := squareChart u v
     (p.1 + min p.1 p.2, p.2 + min p.1 p.2)) = (u,v) := by
  dsimp [squareChart]
  by_cases h : u ≤ v
  · rw [min_eq_left h, min_eq_left (show u-u/2 ≤ v-u/2 by linarith)]
    congr 1 <;> ring
  · have h' : v ≤ u := le_of_not_ge h
    rw [min_eq_right h', min_eq_right (show v-v/2 ≤ u-v/2 by linarith)]
    congr 1 <;> ring

theorem chartTriangle (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hu' : u ≤ 1) (hv' : v ≤ 1) :
    0 ≤ (squareChart u v).1 ∧ 0 ≤ (squareChart u v).2 ∧
      (squareChart u v).1 + (squareChart u v).2 ≤ 1 := by
  dsimp [squareChart]
  by_cases h : u ≤ v
  · rw [min_eq_left h]
    constructor
    · linarith
    constructor <;> linarith
  · rw [min_eq_right (le_of_not_ge h)]
    constructor
    · linarith
    constructor <;> linarith

theorem chartZeroEdge (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (squareChart u v).2 = 0 ↔ v = 0 := by
  dsimp [squareChart]
  by_cases h : u ≤ v
  · rw [min_eq_left h]
    constructor <;> intro he <;> linarith
  · rw [min_eq_right (le_of_not_ge h)]
    constructor <;> intro he <;> linarith

theorem equalLevelComparable {A B : Type*} [PartialOrder A] [Preorder B]
    {w : A → B} (hw : StrictMono w) {x y : A}
    (h : x ≤ y) (he : w x = w y) : x = y := by
  by_contra hn
  exact (ne_of_lt (hw (lt_of_le_of_ne h hn))) he

#print axioms chartInverse
#print axioms chartTriangle
#print axioms chartZeroEdge
#print axioms equalLevelComparable
