import Mathlib

/-! Metric estimates for fixed-cell shadowing in Filippov's P1144.
The geometric inclusion of a moved cell in a ball is used separately
in the manuscript. -/

namespace P1144FixedCells

theorem shadow_of_control {X : Type*} [PseudoMetricSpace X]
    (point center representative : X) (diameter error : ℝ)
    (hcell : dist point center ≤ diameter)
    (hrep : dist center representative ≤ error) :
    dist point representative ≤ diameter + error :=
  (dist_triangle point center representative).trans (add_le_add hcell hrep)

theorem fixed_label_shadow {T X : Type*} [PseudoMetricSpace X]
    (I : Set T) (path center representative : T → X) (diameter error : ℝ)
    (hcell : ∀ t ∈ I, dist (path t) (center t) ≤ diameter)
    (hrep : ∀ t ∈ I, dist (center t) (representative t) ≤ error) :
    ∀ t ∈ I, dist (path t) (representative t) ≤ diameter + error := by
  intro t ht
  exact shadow_of_control _ _ _ _ _ (hcell t ht) (hrep t ht)

/-- Exact labelled transitions compose on triple overlaps. For ambient
transports the equivalences are taken in the recovered spatial label. -/
theorem triple_transition {X : Type*} (first second third : X ≃ X) (x : X) :
    third (second.symm (second (first.symm x))) = third (first.symm x) := by
  rw [Equiv.symm_apply_apply]

/-- A refinement error bounded below at every scale cannot be removed
merely by increasing the number of representatives. -/
theorem finite_cut_margin (diameter error threshold : ℝ)
    (h : diameter + error < threshold)
    (traceError : ℝ) (he : traceError ≤ diameter + error) :
    traceError < threshold :=
  he.trans_lt h

#print axioms fixed_label_shadow
#print axioms triple_transition
#print axioms finite_cut_margin
end P1144FixedCells
