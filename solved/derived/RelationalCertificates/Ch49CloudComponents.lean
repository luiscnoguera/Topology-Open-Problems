import Mathlib

namespace CloudComponents
set_option autoImplicit false
set_option warningAsError true
variable {V L : Type}

inductive Path (edge : V → V → Prop) : V → V → Prop
  | refl (x : V) : Path edge x x
  | step {x y z : V} : edge x y → Path edge y z → Path edge x z

theorem path_preserves (edge : V → V → Prop) (label : V → L)
    (sep : ∀ x y, edge x y → label x = label y)
    {x y : V} (h : Path edge x y) : label x = label y := by
  induction h with
  | refl => rfl
  | step he _ ih => exact (sep _ _ he).trans ih

theorem cluster_iff (edge : V → V → Prop) (label : V → L)
    (sep : ∀ x y, edge x y → label x = label y)
    (conn : ∀ x y, label x = label y → Path edge x y) (x y : V) :
    Path edge x y ↔ label x = label y :=
  ⟨path_preserves edge label sep, conn x y⟩

theorem common_partition {M : Type} (edge : V → V → Prop)
    (a : V → L) (b : V → M)
    (sa : ∀ x y, edge x y → a x = a y)
    (sb : ∀ x y, edge x y → b x = b y)
    (ca : ∀ x y, a x = a y → Path edge x y)
    (cb : ∀ x y, b x = b y → Path edge x y) (x y : V) :
    a x = a y ↔ b x = b y :=
  (cluster_iff edge a sa ca x y).symm.trans (cluster_iff edge b sb cb x y)

theorem threshold_gap (rho delta : ℝ) (hd : 0 < delta) (h : 10*delta < rho) :
    2*delta ≤ rho ∧ rho < 2*rho-2*delta := by
  constructor <;> linarith

theorem no_cross_edge (gap d1 d2 edgeLen T : ℝ)
    (hgap : gap ≤ d1+edgeLen+d2) (h1 : d1 < T) (h2 : d2 < T)
    (hsep : 3*T ≤ gap) : ¬ edgeLen ≤ T := by
  intro h
  linarith

#print axioms path_preserves
#print axioms cluster_iff
#print axioms common_partition
#print axioms threshold_gap
#print axioms no_cross_edge
theorem angle_bound (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1/10) :
    3*s + 2*s^2 + 2*s^3 ≤ (161:ℝ)/500 := by
  have h2 : s^2 ≤ (1:ℝ)/100 := by nlinarith [mul_nonneg hs (sub_nonneg.mpr hs')]
  have h3 : s^3 ≤ (1:ℝ)/1000 := by
    calc
      s^3 = s^2*s := by ring
      _ ≤ (1:ℝ)/100*s := mul_le_mul_of_nonneg_right h2 hs
      _ ≤ (1:ℝ)/1000 := by linarith
  linarith

theorem short_chord_impossible (w t n : ℝ)
    (hw : 0 < w) (hp : w^2 = t^2+n^2)
    (ht : t^2 ≤ w^2/4) (hn : n^2 ≤ w^2/10000) : False := by
  nlinarith [sq_pos_of_pos hw]

#print axioms angle_bound
#print axioms short_chord_impossible
end CloudComponents
