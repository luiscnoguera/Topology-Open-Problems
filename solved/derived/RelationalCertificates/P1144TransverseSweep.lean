import Mathlib

namespace P1144TransverseSweep

theorem upper_concat (s0 s1 s2 x0 x1 x2 M : ℝ)
    (h01 : x1-x0 ≤ M*(s1-s0)) (h12 : x2-x1 ≤ M*(s2-s1)) :
    x2-x0 ≤ M*(s2-s0) := by
  calc
    x2-x0 = (x1-x0)+(x2-x1) := by ring
    _ ≤ M*(s1-s0)+M*(s2-s1) := add_le_add h01 h12
    _ = M*(s2-s0) := by ring

theorem tilted_margin (s1 s2 x1 x2 M v : ℝ)
    (hx : x2-x1 ≤ M*(s2-s1)) :
    (x2-v*s2)-(x1-v*s1) ≤ -(v-M)*(s2-s1) := by
  calc
    (x2-v*s2)-(x1-v*s1) = (x2-x1)-v*(s2-s1) := by ring
    _ ≤ M*(s2-s1)-v*(s2-s1) := sub_le_sub_right hx _
    _ = -(v-M)*(s2-s1) := by ring

theorem tilted_strict (s1 s2 x1 x2 M v : ℝ)
    (hs : s1<s2) (hv : M<v) (hx : x2-x1 ≤ M*(s2-s1)) :
    x2-v*s2 < x1-v*s1 := by
  have hm := tilted_margin s1 s2 x1 x2 M v hx
  have hp : 0 < (v-M)*(s2-s1) := mul_pos (sub_pos.mpr hv) (sub_pos.mpr hs)
  linarith

theorem each_level_once (f : ℝ → ℝ) (h : StrictAnti f)
    (s t : ℝ) (heq : f s = f t) : s = t :=
  h.injective heq

theorem finite_crossing_count {Cross Face : Type*} [Fintype Cross] [Fintype Face]
    (level : Cross → Face) (h : Function.Injective level) :
    Fintype.card Cross ≤ Fintype.card Face :=
  Fintype.card_le_of_injective level h

theorem finite_chain_modulus {X : Type*} [MetricSpace X]
    (x : ℕ → X) (b : ℝ) (n : ℕ)
    (h : ∀ k < n, dist (x k) (x (k+1)) ≤ b) :
    dist (x 0) (x n) ≤ (n : ℝ)*b := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h0 := ih (fun k hk => h k (by omega))
    calc
      dist (x 0) (x (n+1)) ≤ dist (x 0) (x n) + dist (x n) (x (n+1)) :=
        dist_triangle _ _ _
      _ ≤ (n : ℝ)*b+b := add_le_add h0 (h n (by omega))
      _ = (↑(n+1) : ℝ)*b := by push_cast; ring

#print axioms upper_concat
#print axioms tilted_margin
#print axioms tilted_strict
#print axioms each_level_once
#print axioms finite_crossing_count
#print axioms finite_chain_modulus

end P1144TransverseSweep
