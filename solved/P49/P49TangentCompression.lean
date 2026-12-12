import Mathlib

namespace TangentCompression
open Set
noncomputable def score (x u v : ℝ) : ℝ := ((u-x)^2+v^2)/(2*v)

theorem small_score (x u v e : ℝ) (hv : 0 < v) (he : 0 < e)
    (hs : score x u v < e) : v < 2*e ∧ |u-x| < e := by
  have h := (div_lt_iff₀ (by positivity : 0 < 2*v)).mp hs
  have hsq : (u-x)^2 < e^2 := by nlinarith [sq_nonneg (v-e)]
  constructor
  · by_contra hn
    push_neg at hn
    have hh := mul_nonneg hv.le (sub_nonneg.mpr hn)
    nlinarith [sq_nonneg (u-x)]
  · rw [abs_lt]
    constructor
    · by_contra hn
      push_neg at hn
      nlinarith [mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ e-(u-x) by linarith)]
    · by_contra hn
      push_neg at hn
      nlinarith [mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ u-x+e by linarith)]

theorem sq_of_abs_le {a b : ℝ} (_hb : 0 ≤ b) (h : |a| ≤ b) : a^2 ≤ b^2 := by
  obtain ⟨hl,hr⟩ := abs_le.mp h
  nlinarith [mul_nonneg (sub_nonneg.mpr hr) (show 0 ≤ b+a by linarith)]

/-- Nearby representative points hit the requested tangent disc. -/
theorem hit_score (x u v h : ℝ) (hh : 0 < h)
    (hl : h/2 ≤ v) (hu : v ≤ 2*h) (hx : |u-x| ≤ 2*h) :
    score x u v ≤ 8*h := by
  have hv : 0 < v := by linarith
  have h1 := sq_of_abs_le (by positivity : 0 ≤ 2*h) hx
  have h2 := sq_of_abs_le (by positivity : 0 ≤ 2*h)
    (show |v| ≤ 2*h by rwa [abs_of_pos hv])
  apply (div_le_iff₀ (by positivity : 0 < 2*v)).mpr
  nlinarith [mul_nonneg hh.le (show 0 ≤ 2*v-h by linarith)]

/-- A square-distance height budget excludes every earlier closed layer. -/
theorem avoid_score (y x u v h : ℝ) (hh : 0 < h) (h1 : h ≤ 1)
    (hl : h/2 ≤ v) (hu : v ≤ 2*h) (hp : |u-x| ≤ h/2)
    (hd : 16*h ≤ (x-y)^2) : 1 ≤ score y u v := by
  have hv : 0 < v := by linarith
  have hsq := sq_of_abs_le (by positivity : 0 ≤ h/2) hp
  have hh2 : h^2 ≤ h := by nlinarith [mul_nonneg hh.le (sub_nonneg.mpr h1)]
  have htri : (x-y)^2 ≤ 2*(u-y)^2+2*(u-x)^2 := by
    nlinarith [sq_nonneg ((u-y)+(u-x))]
  apply (le_div_iff₀ (by positivity : 0 < 2*v)).mpr
  nlinarith [sq_nonneg v]

/-- For a fixed stage with a local lower height bound, no tangent
accumulation at y is possible, even if infinitely many points were selected. -/
theorem local_floor {I : Type*} (x u v h : I → ℝ) (y d c : ℝ)
    (hd : 0 < d) (hc : 0 < c)
    (hh : ∀ i, 0 < h i) (hl : ∀ i, h i/2 ≤ v i)
    (hp : ∀ i, |u i-x i| ≤ h i/2)
    (hlocal : ∀ i, |x i-y| < d → c ≤ h i) :
    ∃ e > 0, ∀ i, e ≤ score y (u i) (v i) := by
  let e := min (d/4) (c/4)
  have he : 0 < e := lt_min (by positivity) (by positivity)
  refine ⟨e,he,?_⟩
  intro i
  by_contra hn
  have hv : 0 < v i := by linarith [hh i,hl i]
  obtain ⟨hvsmall,husmall⟩ := small_score y (u i) (v i) e hv he (lt_of_not_ge hn)
  have hs : h i < 4*e := by linarith [hl i]
  have htri : |x i-y| ≤ |u i-x i|+|u i-y| := by
    calc
      |x i-y| = |(x i-u i)+(u i-y)| := by ring_nf
      _ ≤ |x i-u i|+|u i-y| := abs_add_le _ _
      _ = |u i-x i|+|u i-y| := by rw [abs_sub_comm (x i) (u i)]
  have hx : |x i-y| < d := by
    have he' : e ≤ d/4 := min_le_left _ _
    linarith [hp i]
  have he' : e ≤ c/4 := min_le_right _ _
  linarith [hlocal i hx]

/-- Finite-stage minima, with one common tail exclusion. -/
theorem ranked_floor {I : Type*} (r : I → ℕ) (s : I → ℝ) (N : ℕ)
    (htail : ∀ i, N ≤ r i → 1 ≤ s i)
    (hstage : ∀ n, ∃ e > 0, ∀ i, r i = n → e ≤ s i) :
    ∃ e > 0, ∀ i, e ≤ s i := by
  have hfin : ∀ m : ℕ, ∃ e > 0, e ≤ 1 ∧ ∀ i, r i < m → e ≤ s i := by
    intro m
    induction m with
    | zero => exact ⟨1,by norm_num,le_rfl,by omega⟩
    | succ m ih =>
      obtain ⟨a,ha,ha1,hA⟩ := ih
      obtain ⟨b,hb,hB⟩ := hstage m
      refine ⟨min a b,lt_min ha hb,(min_le_left _ _).trans ha1,?_⟩
      intro i hi
      by_cases h : r i < m
      · exact (min_le_left _ _).trans (hA i h)
      · exact (min_le_right _ _).trans (hB i (by omega))
  obtain ⟨e,he,he1,hE⟩ := hfin N
  exact ⟨e,he,fun i => if h : r i < N then hE i h else he1.trans (htail i (by omega))⟩

/-- In the tangent-disc representation a positive floor and a hit for each
radius yield closed increasing strata on the ordinary real subspace. -/
theorem closed_strata {X : Type*} [TopologicalSpace X] (a : X → ℝ)
    (ha : Continuous a) (R : X → ℝ)
    {I : Type*} (u v : I → ℝ) (_hv : ∀ i, 0 < v i)
    (floor : ∀ x, ∃ e > 0, ∀ i, e ≤ score (a x) (u i) (v i))
    (hit : ∀ x, ∃ i, score (a x) (u i) (v i) < R x) :
    ∃ F : ℕ → Set X, (∀ n, IsClosed (F n)) ∧ Monotone F ∧
      (∀ x, ∃ n, x ∈ F n) ∧
      ∀ n x, x ∈ F n → 1/((n:ℝ)+1) < R x := by
  let F (n : ℕ) : Set X := {x | ∀ i, 1/((n:ℝ)+1) ≤ score (a x) (u i) (v i)}
  refine ⟨F,?_,?_,?_,?_⟩
  · intro n
    have hEq : F n = ⋂ i : I, {x | 1/((n:ℝ)+1) ≤ score (a x) (u i) (v i)} := by
      ext x
      simp [F]
    rw [hEq]
    apply isClosed_iInter
    intro i
    apply isClosed_le continuous_const
    unfold score
    exact (((continuous_const.sub ha).pow 2).add continuous_const).div_const _
  · intro n m hnm x hx i
    have hnm' : (n:ℝ) ≤ (m:ℝ) := by exact_mod_cast hnm
    have hpos : 0 < (n:ℝ)+1 := by positivity
    exact (one_div_le_one_div_of_le hpos (by linarith : (n:ℝ)+1 ≤ (m:ℝ)+1)).trans (hx i)
  · intro x
    obtain ⟨e,he,hE⟩ := floor x
    obtain ⟨n,hn⟩ := exists_nat_gt (1/e)
    refine ⟨n,fun i => ?_⟩
    have hp : 0 < (n:ℝ)+1 := by positivity
    have hprod := (div_lt_iff₀ he).mp hn
    have hle : 1/((n:ℝ)+1) ≤ e := by
      apply (div_le_iff₀ hp).mpr
      nlinarith
    exact hle.trans (hE i)
  · intro n x hx
    obtain ⟨i,hi⟩ := hit x
    exact (hx i).trans_lt hi

/-- Relative perturbations preserve avoidance of the bottom boundary. -/
theorem perturb_score (y x u h v : ℝ) (hh : 0 < h)
    (hl : h/2 ≤ v) (hu : v ≤ 2*h) (hp : |u-x| ≤ h/2) :
    score y x h ≤ 12 * score y u v := by
  have hv : 0 < v := by linarith
  have hs := sq_of_abs_le (by positivity : 0 ≤ h/2) hp
  have hh2 : h^2 ≤ 4*v^2 := by
    nlinarith [mul_nonneg (show 0 ≤ 2*v-h by linarith) (show 0 ≤ 2*v+h by positivity)]
  have hnum : (x-y)^2+h^2 ≤ 6*((u-y)^2+v^2) := by
    nlinarith [sq_nonneg ((u-y)+(u-x)),sq_nonneg (u-y)]
  calc
    score y x h ≤ (6*((u-y)^2+v^2))/(2*h) :=
      div_le_div_of_nonneg_right hnum (by positivity)
    _ ≤ (6*((u-y)^2+v^2))/v :=
      div_le_div_of_nonneg_left (by positivity) hv (by linarith)
    _ = 12*score y u v := by unfold score; ring

#print axioms perturb_score
#print axioms small_score
#print axioms hit_score
#print axioms avoid_score
#print axioms local_floor
#print axioms ranked_floor
#print axioms closed_strata
end TangentCompression
