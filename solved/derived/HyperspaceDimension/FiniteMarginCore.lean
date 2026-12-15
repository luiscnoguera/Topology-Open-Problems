import Mathlib

namespace HyperspaceDimension

open Set
variable {M I : Type*} [MetricSpace M]

/-- Open metric thickening, expressed by actual witnesses. -/
def near (C : Set M) (e : ℝ) : Set M :=
  {y | ∃ c ∈ C, dist y c < e}

/-- Every point near a covered set lies near one cover member. -/
theorem cover_transfer (X Y : Set M) (C : I → Set M) (e : ℝ)
    (hc : ∀ x ∈ X, ∃ i, x ∈ C i)
    (hy : ∀ y ∈ Y, y ∈ near X e) :
    ∀ y ∈ Y, ∃ i, y ∈ near (C i) e := by
  intro y hyY
  obtain ⟨x, hx, hd⟩ := hy y hyY
  obtain ⟨i, hi⟩ := hc x hx
  exact ⟨i, x, hi, hd⟩

/-- A strict margin on a forbidden intersection prevents its
appearance after thickening. -/
theorem forbidden_overlap (X : Set M) (C : I → Set M)
    (J : Set I) (e margin : ℝ) (y : M)
    (hm : ∀ x ∈ X, ∃ i ∈ J, ∀ c ∈ C i, margin ≤ dist x c)
    (hsep : 2 * e ≤ margin)
    (hy : y ∈ near X e) :
    ¬ (∀ i ∈ J, y ∈ near (C i) e) := by
  intro h
  obtain ⟨x, hx, hxy⟩ := hy
  obtain ⟨i, hi, hmc⟩ := hm x hx
  obtain ⟨c, hc, hyc⟩ := h i hi
  have ht := dist_triangle x y c
  rw [dist_comm x y] at ht
  linarith [hmc c hc]

/-- Thickening increases a diameter bound by at most twice its radius. -/
theorem mesh_transfer (C : Set M) (e D : ℝ)
    (hD : ∀ a ∈ C, ∀ b ∈ C, dist a b ≤ D)
    (y z : M) (hy : y ∈ near C e) (hz : z ∈ near C e) :
    dist y z < D + 2 * e := by
  obtain ⟨a, ha, hya⟩ := hy
  obtain ⟨b, hb, hzb⟩ := hz
  have h1 := dist_triangle y a z
  have h2 := dist_triangle a b z
  rw [dist_comm b z] at h2
  linarith [hD a ha b hb]

/-- For a product with the max metric, an approximating grid
witness at the nearest prefix attains the common lower bound. -/
theorem max_prefix_distance (a b r : ℝ)
    (ha : a = r) (hb : b ≤ r) : max a b = r := by
  rw [ha, max_eq_left hb]

/-- The lower bound applies regardless of the grid coordinate. -/
theorem max_prefix_lower (a b r : ℝ) (ha : r ≤ a) :
    r ≤ max a b :=
  ha.trans (le_max_left _ _)

#print axioms cover_transfer
#print axioms forbidden_overlap
#print axioms mesh_transfer
#print axioms max_prefix_distance
#print axioms max_prefix_lower

end HyperspaceDimension
