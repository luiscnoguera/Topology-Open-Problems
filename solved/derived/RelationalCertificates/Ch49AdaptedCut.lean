import Mathlib

/-! Moving cuts with a compact parameter space. The selected root is continuous
without a derivative estimate in the parameter. Quantitative estimates below
use only two radii in the same fiber. -/
open Set Topology
namespace AdaptedCut

variable {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]

theorem continuous_root (l u : ℝ) (H : Z × Set.Icc l u → ℝ) (hc : Continuous H)
    (R : ℝ) (root : Z → Set.Icc l u) (hr : ∀ z, H (z,root z) = R)
    (hu : ∀ z r, H (z,r) = R → r = root z) : Continuous root := by
  let G := {p : Z × Set.Icc l u | H p = R}
  have hg : IsClosed G := isClosed_eq hc continuous_const
  letI : CompactSpace G := isCompact_iff_compactSpace.mp hg.isCompact
  let f : G → Z := fun p => p.val.1
  have hf : Continuous f := continuous_fst.comp continuous_subtype_val
  have hi : Function.Injective f := by
    intro a b he
    apply Subtype.ext
    apply Prod.ext he
    exact (hu a.val.1 a.val.2 a.property).trans
      ((congrArg root he).trans (hu b.val.1 b.val.2 b.property).symm)
  let g : Z → G := fun z => ⟨(z,root z),hr z⟩
  have hcg : Continuous g := (hf.isClosedEmbedding hi).isEmbedding.continuous_iff.mpr
    (show Continuous (f ∘ g) from continuous_id)
  exact continuous_snd.comp (continuous_subtype_val.comp hcg)

theorem root_shift (H : ℝ → ℝ) (R r ε : ℝ) (h : H r = R)
    (hclose : |H r-r| ≤ ε) : |r-R| ≤ ε := by
  rw [h,abs_sub_comm] at hclose
  exact hclose

theorem root_comparison (f g : ℝ → ℝ) (r s R ε : ℝ)
    (hf : f r = R) (hg : g s = R) (hclose : |f s - g s| ≤ ε)
    (hlower : |s-r| / 2 ≤ |f s - f r|) : |r-s| ≤ 2*ε := by
  rw [hf] at hlower
  rw [hg] at hclose
  rw [abs_sub_comm r s]
  linarith

/-- Radial interpolation with a root inside the middle half of the band.
The lower bound is uniform for all isotopy times and relative subsets. -/
theorem isotopy_slope (R h r t : ℝ) (hh : 0 < h) (hr : |r-R| ≤ h/2)
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    let q := (1-t)*R+t*r
    h/2 ≤ q-(R-h) ∧ q-(R-h) ≤ 3*h/2 ∧
    h/2 ≤ R+h-q ∧ R+h-q ≤ 3*h/2 := by
  have h₁ := mul_le_mul_of_nonneg_left (abs_le.mp hr).1 ht.1
  have h₂ := mul_le_mul_of_nonneg_left (abs_le.mp hr).2 ht.1
  have h₃ := mul_le_mul_of_nonneg_right ht.2 hh.le
  dsimp only
  constructor
  · linarith
  · exact ⟨by linarith,by linarith,by linarith⟩

#print axioms continuous_root
#print axioms root_shift
#print axioms root_comparison
#print axioms isotopy_slope
end AdaptedCut

open Filter
open scoped NNReal Topology

namespace PlaqueTransport
variable {P E : Type*} [TopologicalSpace P] [NormedAddCommGroup E] [CompleteSpace E]
    {q : ℝ≥0}

/-- A uniform contraction requires continuity in the parameter only with
the spatial argument held fixed. -/
theorem continuous_solution (F : P → E → E)
    (hc : ∀ x, Continuous (fun p => F p x))
    (h : ∀ p, ContractingWith q (F p)) :
    Continuous (fun p => ContractingWith.fixedPoint (F p) (h p)) := by
  let x (p : P) := ContractingWith.fixedPoint (F p) (h p)
  apply continuous_iff_continuousAt.mpr
  intro p
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hq : 0 < 1 - (q : ℝ) := (h p).one_sub_K_pos
  have ht : Tendsto (fun z => F z (x p)) (𝓝 p) (𝓝 (x p)) := by
    have he : F p (x p) = x p := (h p).fixedPoint_isFixedPt
    have ht' : Tendsto (fun z => F z (x p)) (𝓝 p) (𝓝 (F p (x p))) := (hc (x p)).continuousAt
    rw [he] at ht'
    exact ht'
  filter_upwards [Metric.tendsto_nhds.mp ht (ε * (1 - (q : ℝ))) (mul_pos hε hq)] with z hz
  change dist (x z) (x p) < ε
  rw [dist_comm]
  apply lt_of_le_of_lt ((h z).dist_fixedPoint_le (x p))
  rw [dist_comm (x p)]
  exact (div_lt_iff₀ hq).mpr hz

/-- Solve x + D(p,x) = b(p), with a continuous solution and pointwise
uniqueness. Parameters can include the transverse label and isotopy time. -/
theorem plaque_inverse (D : P → E → E) (b : P → E) (hb : Continuous b)
    (hc : ∀ x, Continuous (fun p => D p x))
    (hq : q < 1) (hd : ∀ p, LipschitzWith q (D p)) :
    ∃ g : P → E, Continuous g ∧ ∀ p x, x + D p x = b p ↔ x = g p := by
  let F (p : P) (x : E) := b p - D p x
  have hf (p : P) : ContractingWith q (F p) := by
    refine ⟨hq,LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    have he : dist (F p x) (F p y) = dist (D p y) (D p x) := by
      rw [dist_eq_norm,dist_eq_norm]
      congr 1
      unfold F
      abel
    rw [he,dist_comm (D p y)]
    exact (hd p).dist_le_mul x y
  refine ⟨_,continuous_solution F (fun x => hb.sub (hc x)) hf,?_⟩
  intro p x
  constructor
  · intro hx
    apply (hf p).fixedPoint_unique
    exact sub_eq_iff_eq_add.mpr hx.symm
  · intro hx
    have he : F p x = x := by rw [hx]; exact (hf p).fixedPoint_isFixedPt
    exact (sub_eq_iff_eq_add.mp he).symm

/-- Transport between maps is the identity at every point where their
values already agree. This is the support control for successive patches. -/
theorem relative_transport (D : P → E → E) (a b : P → E)
    (hb : Continuous b)
    (hc : ∀ x, Continuous (fun p => D p x))
    (hq : q < 1) (hd : ∀ p, LipschitzWith q (D p)) :
    ∃ g : P → E, Continuous g ∧ (∀ p, g p + D p (g p) = b p) ∧
      ∀ p, a p + D p (a p) = b p → g p = a p := by
  obtain ⟨g,hg,he⟩ := plaque_inverse D b hb hc hq hd
  exact ⟨g,hg,fun p => (he p _).mpr rfl,fun p hp => ((he p _).mp hp).symm⟩

#print axioms continuous_solution
#print axioms plaque_inverse
#print axioms relative_transport
end PlaqueTransport

namespace PlaqueTransport
variable {E : Type*} [NormedAddCommGroup E]

/-- If the two displacement maps have Lipschitz constants at most 1/4,
the transition displacement has Lipschitz constant at most 2/3. -/
theorem transition_bound (a b L : E → E)
    (ha : ∀ x y, ‖a x - a y‖ ≤ ‖x-y‖ / 4)
    (hb : ∀ x y, ‖b x - b y‖ ≤ ‖x-y‖ / 4)
    (he : ∀ x, L x + b (L x) = x + a x) (x y : E) :
    ‖(L x-x)-(L y-y)‖ ≤ (2/3 : ℝ)*‖x-y‖ := by
  have hd (z : E) : L z-z = a z-b (L z) := by
    calc
      L z-z = L z+b (L z)-z-b (L z) := by abel
      _ = a z-b (L z) := by rw [he z]; abel
  have ht : ‖L x-L y‖ ≤ ‖(L x-x)-(L y-y)‖ + ‖x-y‖ := by
    have h := norm_add_le ((L x-x)-(L y-y)) (x-y)
    rw [show (L x-x)-(L y-y)+(x-y)=L x-L y by abel] at h
    exact h
  have hs : ‖(L x-x)-(L y-y)‖ ≤ ‖a x-a y‖ + ‖b (L x)-b (L y)‖ := by
    rw [hd x,hd y,show (a x-b (L x))-(a y-b (L y)) =
      (a x-a y)-(b (L x)-b (L y)) by abel]
    exact norm_sub_le _ _
  linarith [ha x y,hb (L x) (L y)]

#print axioms transition_bound
end PlaqueTransport
