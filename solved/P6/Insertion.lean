import Mathlib
open Set Filter Topology
namespace Insertion
noncomputable section
variable {X : Type*} [TopologicalSpace X]

def Cleave (A : Set X) (F : X → ℝ) : Prop :=
  ∀ x ∈ A, ∀ y ∉ A, F x ≠ F y

def step (h : X → ℝ) (a : ℝ) (g : X → ℝ) (x : X) : ℝ :=
  if h x < a then 0 else if a < h x then 1 else g x

def Match (h : X → ℝ) (a : ℝ) (g : X → ℝ) : Prop :=
  ∀ x, h x = a → ∀ᶠ y in 𝓝 x, (h y < a → g y = 0) ∧ (a < h y → g y = 1)

theorem atBoundary (f g : X → ℝ) (x : X) (hf : ContinuousAt f x)
    (h : g =ᶠ[𝓝 x] f) : ContinuousAt g x :=
  ContinuousAt.congr_of_eventuallyEq hf h

theorem stepCont {h g : X → ℝ} {a : ℝ} (hh : Continuous h) (hg : Continuous g)
    (hm : Match h a g) : Continuous (step h a g) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  rcases lt_trichotomy (h x) a with hx|hx|hx
  · apply atBoundary (fun _ => 0) _ x continuousAt_const
    filter_upwards [(isOpen_lt hh continuous_const).mem_nhds hx] with y hy
    exact if_pos hy
  · apply atBoundary g _ x hg.continuousAt
    filter_upwards [hm x hx] with y hy
    unfold step
    split_ifs with h1 h2
    · exact (hy.1 h1).symm
    · exact (hy.2 h2).symm
    · rfl
  · apply atBoundary (fun _ => 1) _ x continuousAt_const
    filter_upwards [(isOpen_lt continuous_const hh).mem_nhds hx] with y hy
    change a < h y at hy
    simp [step,hy,not_lt.mpr hy.le]

theorem insertMonotone {f g : ℕ → ℝ} (hf : Summable f) (hg : Summable g)
    (h : ∀ n, f n ≤ g n) : ∑' n, f n ≤ ∑' n, g n := by
  exact Summable.tsum_mono hf hg h

theorem realInsertion (A : Set X) (h : X → ℝ) (hh : Continuous h)
    (a : ℕ → ℝ) (g : ℕ → X → ℝ) (hg : ∀ n, Continuous (g n))
    (unique : ∀ k n, a k = a n → g k = g n)
    (bound : ∀ n x, g n x ∈ Icc (0 : ℝ) 1)
    (hm : ∀ n, Match h (a n) (g n))
    (sep : ∀ x ∈ A, ∀ y ∉ A, h x = h y → ∃ n, h x = a n ∧ g n x ≠ g n y) :
    ∃ F : X → ℝ, Continuous F ∧ Cleave A F := by
  let w := fun n : ℕ => (1/2 : ℝ)^n
  have hw : Summable w := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have pos (n) : 0 < w n := by unfold w; positivity
  let s := fun n => step h (a n) (g n)
  have bs (n x) : s n x ∈ Icc (0 : ℝ) 1 := by
    unfold s step
    split_ifs <;> first | exact bound n x | simp
  let t := fun n x => w n * s n x
  have nn (n x) : 0 ≤ t n x := mul_nonneg (pos n).le (bs n x).1
  have ub (n x) : t n x ≤ w n := mul_le_of_le_one_right (pos n).le (bs n x).2
  have sm (x) : Summable (fun n => t n x) :=
    Summable.of_nonneg_of_le (fun n => nn n x) (fun n => ub n x) hw
  let F := fun x => h x + ∑' n, t n x
  have hc : Continuous F := hh.add (continuous_tsum (f := t)
    (fun n => continuous_const.mul (stepCont hh (hg n) (hm n))) hw
    (fun n x => by rw [Real.norm_eq_abs,abs_of_nonneg (nn n x)]; exact ub n x))
  have strict (x y) (hl : h x < h y) : F x < F y := by
    apply add_lt_add_of_lt_of_le hl (insertMonotone (sm x) (sm y) ?_)
    intro n
    apply mul_le_mul_of_nonneg_left _ (pos n).le
    by_cases hx : h x < a n
    · exact (show s n x = 0 from if_pos hx).le.trans (bs n y).1
    · have hy := (le_of_not_gt hx).trans_lt hl
      have he : s n y = 1 := by simp [s,step,hy,not_lt.mpr hy.le]
      exact (bs n x).2.trans he.ge
  have tie (x y) (he : h x = h y) (n) (ha : h x = a n) (l : g n x < g n y) :
      F x < F y ∨ ∃ k, a k = a n ∧ g k y < g k x := by
    by_cases hbad : ∃ k, a k = a n ∧ g k y < g k x
    · exact Or.inr hbad
    left
    unfold F
    rw [he]
    apply add_lt_add_of_le_of_lt le_rfl
    apply Summable.tsum_lt_tsum (i := n) _ _ (sm x) (sm y)
    · intro k
      apply mul_le_mul_of_nonneg_left _ (pos k).le
      rcases lt_trichotomy (h x) (a k) with e|e|e
      · simp [s,step,← he,e]
      · have b : g k x ≤ g k y := le_of_not_gt fun p => hbad ⟨k,e.symm.trans ha,p⟩
        simpa [s,step,← he,e] using b
      · simp [s,step,← he,e,not_lt.mpr e.le]
    · apply mul_lt_mul_of_pos_left _ (pos n)
      simpa [s,step,← he,ha] using l
  refine ⟨F,hc,?_⟩
  intro x hx y hy eq
  rcases lt_trichotomy (h x) (h y) with l|l|l
  · exact (strict x y l).ne eq
  · obtain ⟨n,ha,hne⟩ := sep x hx y hy l
    rcases lt_or_gt_of_ne hne with p|p
    · rcases tie x y l n ha p with b|⟨k,hk,b⟩
      · exact b.ne eq
      · exact (not_lt_of_ge p.le) (by rwa [unique k n hk] at b)
    · rcases tie y x l.symm n (l.symm.trans ha) p with b|⟨k,hk,b⟩
      · exact b.ne eq.symm
      · exact (not_lt_of_ge p.le) (by rwa [unique k n hk] at b)
  · exact (strict y x l).ne eq.symm
#print axioms atBoundary
#print axioms stepCont
#print axioms insertMonotone
#print axioms realInsertion
