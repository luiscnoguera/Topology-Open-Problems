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
