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

/-- A cell budget strictly below the forbidden-set margin excludes
all traces satisfying the shadow estimate. -/
theorem finite_cut_margin (diameter error threshold : ℝ)
    (h : diameter + error < threshold)
    (traceError : ℝ) (he : traceError ≤ diameter + error) :
    traceError < threshold :=
  he.trans_lt h

/-- Opposite endpoint orders force a shared point at an interior time.
The result applies to the horizontal fold, where the height is constant. -/
theorem interior_crossing (f g : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) (hg : ContinuousOn g (Set.Icc a b))
    (hstart : f a < g a) (hend : g b < f b) :
    ∃ t ∈ Set.Ioo a b, f t = g t := by
  have hzero : (0 : ℝ) ∈ Set.Icc ((f-g) a) ((f-g) b) := by
    constructor <;> simp only [Pi.sub_apply]
    · linarith
    · linarith
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc hab (hf.sub hg) hzero
  have eq : f t = g t := sub_eq_zero.mp he
  have hta : a ≠ t := by
    intro h
    subst t
    exact hstart.ne eq
  have htb : t ≠ b := by
    intro h
    subst t
    exact hend.ne eq.symm
  exact ⟨t,⟨lt_of_le_of_ne ht.1 hta,lt_of_le_of_ne ht.2 htb⟩,eq⟩

#print axioms interior_crossing
#print axioms fixed_label_shadow
#print axioms triple_transition
#print axioms finite_cut_margin
end P1144FixedCells
