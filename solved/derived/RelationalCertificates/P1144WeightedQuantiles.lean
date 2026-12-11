import Mathlib

namespace P1144WeightedQuantiles

-- A quantile expressed by a finite lattice of admissible subsets.
-- The admissible family (e.g. weight sum >= a fixed label) is unchanged
-- over the entire trajectory.
def IsQuantile {ι : Type*} (Allowed : Finset ι → Prop)
    (p : ι → ℝ) (q : ℝ) : Prop :=
  (∃ S, Allowed S ∧ ∀ i ∈ S, p i ≤ q) ∧
  (∀ S, Allowed S → ∃ i ∈ S, q ≤ p i)

theorem quantile_upper {ι : Type*} (Allowed : Finset ι → Prop)
    (p v : ι → ℝ) (q z e : ℝ)
    (hq : IsQuantile Allowed p q) (hz : IsQuantile Allowed v z)
    (h : ∀ i, v i ≤ p i + e) :
    z ≤ q + e := by
  obtain ⟨S, hS, hp⟩ := hq.1
  obtain ⟨i, hi, hv⟩ := hz.2 S hS
  linarith [hp i hi, h i]

theorem quantile_nonexpansive {ι : Type*} (Allowed : Finset ι → Prop)
    (p v : ι → ℝ) (q z e : ℝ)
    (hq : IsQuantile Allowed p q) (hz : IsQuantile Allowed v z)
    (h : ∀ i, |p i - v i| ≤ e) :
    |q - z| ≤ e := by
  have h1 := quantile_upper Allowed p v q z e hq hz
    (fun i => by linarith [(abs_le.mp (h i)).1])
  have h2 := quantile_upper Allowed v p z q e hz hq
    (fun i => by linarith [(abs_le.mp (h i)).2])
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem whole_interval_shadow {ι T : Type*} (Allowed : Finset ι → Prop)
    (p v : ι → T → ℝ) (q z w : T → ℝ) (a e : ℝ)
    (hq : ∀ t, IsQuantile Allowed (fun i => p i t) (q t))
    (hz : ∀ t, IsQuantile Allowed (fun i => v i t) (z t))
    (h : ∀ i t, |p i t - v i t| ≤ e)
    (hw : ∀ t, |w t - q t| ≤ a) :
    ∀ t, |w t - z t| ≤ a + e := by
  intro t
  have hqz := quantile_nonexpansive Allowed
    (fun i => p i t) (fun i => v i t) (q t) (z t) e (hq t) (hz t)
    (fun i => h i t)
  have h1 := abs_le.mp (hw t)
  have h2 := abs_le.mp hqz
  exact abs_le.mpr ⟨by linarith [h1.1,h2.1], by linarith [h1.2,h2.2]⟩

-- The regularized CDF is within tau of the unsmoothed cumulative
-- bracket. An atom larger than tau cannot be skipped.
theorem significant_atom_bracket (l0 l1 u0 u1 c tau : ℝ)
    (hl : l1 - tau ≤ c) (hu : c ≤ u0 + tau)
    (hmL : tau < l1-l0) (hmU : tau < u1-u0) :
    l0 < c ∧ c < u1 := by
  constructor <;> linarith

theorem bracket_error (l u x q a : ℝ)
    (hl : x-a ≤ l) (hu : u ≤ x+a)
    (hql : l ≤ q) (hqu : q ≤ u) :
    |x-q| ≤ a := by
  exact abs_le.mpr ⟨by linarith, by linarith⟩

#print axioms quantile_upper
#print axioms quantile_nonexpansive
#print axioms whole_interval_shadow
#print axioms significant_atom_bracket
#print axioms bracket_error

end P1144WeightedQuantiles
