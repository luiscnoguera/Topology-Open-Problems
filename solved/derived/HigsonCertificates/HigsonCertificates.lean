import Mathlib

/-! Metric certificates for the Higson separator bridge (P1001/P1005).
This establishes slowly oscillating functions, not an inductive-dimension
comparison or a full formalization of the Higson compactification. -/
namespace HigsonCertificates
set_option autoImplicit false
set_option warningAsError true
universe u
variable {X : Type u} [MetricSpace X]

def AsymSeparated (o : X) (A B : Set X) : Prop :=
  ∀ r : ℝ, ∃ R : ℝ, ∀ a ∈ A, ∀ b ∈ B,
    R ≤ dist o a → R ≤ dist o b → r < dist a b

def Slow (o : X) (f : X → ℝ) : Prop :=
  ∀ r ε : ℝ, 0 ≤ r → 0 < ε →
    ∃ R : ℝ, ∀ x y : X, R ≤ dist o x → dist x y ≤ r → |f x-f y| < ε

def Vanishes (o : X) (A : Set X) (f : X → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ x ∈ A, R ≤ dist o x → |f x| < ε

noncomputable def sep (A B : Set X) (x : X) : ℝ :=
  (Metric.infDist x A+1)/(Metric.infDist x A+Metric.infDist x B+2)

theorem infDist_abs (A : Set X) (x y : X) :
    |Metric.infDist x A-Metric.infDist y A| ≤ dist x y := by
  rw [abs_le]
  have h1 := Metric.infDist_le_infDist_add_dist (x := x) (y := y) (s := A)
  have h2 := Metric.infDist_le_infDist_add_dist (x := y) (y := x) (s := A)
  rw [dist_comm y x] at h2
  constructor <;> linarith

theorem distance_sum_grows (o : X) (A B : Set X) (hA : A.Nonempty) (hB : B.Nonempty)
    (h : AsymSeparated o A B) (M : ℝ) :
    ∃ R : ℝ, ∀ x : X, R ≤ dist o x → M < Metric.infDist x A+Metric.infDist x B+2 := by
  let K := max M 0+1
  have hK : 0 < K := by dsimp [K]; positivity
  obtain ⟨R,hR⟩ := h (2*K)
  refine ⟨R+K,?_⟩
  intro x hx
  by_contra hn
  have hsum : Metric.infDist x A+Metric.infDist x B+2 ≤ M := le_of_not_gt hn
  have ha : Metric.infDist x A < K := by
    dsimp [K]
    linarith [Metric.infDist_nonneg (x := x) (s := B),le_max_left M 0]
  have hb : Metric.infDist x B < K := by
    dsimp [K]
    linarith [Metric.infDist_nonneg (x := x) (s := A),le_max_left M 0]
  obtain ⟨a,haA,hxa⟩ := (Metric.infDist_lt_iff hA).mp ha
  obtain ⟨b,hbB,hxb⟩ := (Metric.infDist_lt_iff hB).mp hb
  have hfarA : R ≤ dist o a := by
    have ht := dist_triangle o a x
    rw [dist_comm a x] at ht
    linarith
  have hfarB : R ≤ dist o b := by
    have ht := dist_triangle o b x
    rw [dist_comm b x] at ht
    linarith
  have hfar := hR a haA b hbB hfarA hfarB
  have ht := dist_triangle a x b
  rw [dist_comm a x] at ht
  linarith

theorem ratio_bound (a b c d r : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h1 : |a-c| ≤ r) (h2 : |b-d| ≤ r) :
    |(a+1)/(a+b+2)-(c+1)/(c+d+2)| ≤ r/(a+b+2) := by
  let S := a+b+2
  let T := c+d+2
  have hS : 0 < S := by dsimp [S]; positivity
  have hT : 0 < T := by dsimp [T]; positivity
  change |(a+1)/S-(c+1)/T| ≤ r/S
  have he : (a+1)/S-(c+1)/T=((a-c)*(d+1)+(c+1)*(d-b))/(S*T) := by
    field_simp [ne_of_gt hS,ne_of_gt hT]
    dsimp [S,T]
    ring
  rw [he,abs_div,abs_of_pos (mul_pos hS hT)]
  apply (div_le_iff₀ (mul_pos hS hT)).mpr
  have hnum : |(a-c)*(d+1)+(c+1)*(d-b)| ≤ r*T := by
    calc
      _ ≤ |(a-c)*(d+1)|+|(c+1)*(d-b)| := abs_add_le _ _
      _ = |a-c| *(d+1)+(c+1)* |b-d| := by
        rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ d+1),
          abs_of_nonneg (by positivity : 0 ≤ c+1),abs_sub_comm d b]
      _ ≤ r*(d+1)+(c+1)*r := add_le_add
        (mul_le_mul_of_nonneg_right h1 (by positivity))
        (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ = r*T := by dsimp [T]; ring
  have heq : r/S*(S*T)=r*T := by
    field_simp [ne_of_gt hS]
    ring
  rwa [heq]

theorem sep_control (A B : Set X) (x y : X) :
    |sep A B x-sep A B y| ≤ dist x y/(Metric.infDist x A+Metric.infDist x B+2) := by
  exact ratio_bound _ _ _ _ _ Metric.infDist_nonneg Metric.infDist_nonneg
    Metric.infDist_nonneg Metric.infDist_nonneg (infDist_abs A x y) (infDist_abs B x y)

theorem sep_range (A B : Set X) (x : X) : 0 ≤ sep A B x ∧ sep A B x ≤ 1 := by
  have ha : 0 ≤ Metric.infDist x A := Metric.infDist_nonneg
  have hb : 0 ≤ Metric.infDist x B := Metric.infDist_nonneg
  unfold sep
  refine ⟨by positivity,?_⟩
  apply (div_le_iff₀ (by positivity : 0 < Metric.infDist x A+Metric.infDist x B+2)).mpr
  linarith

theorem sep_continuous (A B : Set X) : Continuous (sep A B) := by
  have hA := Metric.continuous_infDist_pt (s := A)
  have hB := Metric.continuous_infDist_pt (s := B)
  unfold sep
  apply Continuous.div (hA.add continuous_const) ((hA.add hB).add continuous_const)
  intro x
  have ha : 0 ≤ Metric.infDist x A := Metric.infDist_nonneg
  have hb : 0 ≤ Metric.infDist x B := Metric.infDist_nonneg
  positivity

/-- An asymptotically disjoint pair has a bounded continuous slowly
oscillating separator with asymptotic values zero and one. -/
theorem higson_separator (o : X) (A B : Set X) (hA : A.Nonempty) (hB : B.Nonempty)
    (h : AsymSeparated o A B) :
    Continuous (sep A B) ∧ (∀ x, 0 ≤ sep A B x ∧ sep A B x ≤ 1) ∧
      Slow o (sep A B) ∧ Vanishes o A (sep A B) ∧
      Vanishes o B (fun x => 1-sep A B x) := by
  refine ⟨sep_continuous A B,sep_range A B,?_,?_,?_⟩
  · intro r ε hr hε
    obtain ⟨R,hR⟩ := distance_sum_grows o A B hA hB h (r/ε)
    refine ⟨R,?_⟩
    intro x y hx hxy
    have hp : 0 < Metric.infDist x A+Metric.infDist x B+2 := by
      have ha : 0 ≤ Metric.infDist x A := Metric.infDist_nonneg
      have hb : 0 ≤ Metric.infDist x B := Metric.infDist_nonneg
      positivity
    apply (sep_control A B x y).trans_lt
    apply (div_lt_iff₀ hp).mpr
    have hh := (div_lt_iff₀ hε).mp (hR x hx)
    nlinarith
  · intro ε hε
    obtain ⟨R,hR⟩ := distance_sum_grows o A B hA hB h (1/ε)
    refine ⟨R,?_⟩
    intro x hx hfar
    rw [abs_of_nonneg (sep_range A B x).1]
    have hp : 0 < Metric.infDist x A+Metric.infDist x B+2 := by
      have ha : 0 ≤ Metric.infDist x A := Metric.infDist_nonneg
      have hb : 0 ≤ Metric.infDist x B := Metric.infDist_nonneg
      positivity
    unfold sep
    apply (div_lt_iff₀ hp).mpr
    rw [Metric.infDist_zero_of_mem hx]
    have hh := (div_lt_iff₀ hε).mp (hR x hfar)
    rw [Metric.infDist_zero_of_mem hx] at hh
    nlinarith
  · intro ε hε
    obtain ⟨R,hR⟩ := distance_sum_grows o A B hA hB h (1/ε)
    refine ⟨R,?_⟩
    intro x hx hfar
    rw [abs_of_nonneg (sub_nonneg.mpr (sep_range A B x).2)]
    have hp : 0 < Metric.infDist x A+Metric.infDist x B+2 := by
      have ha : 0 ≤ Metric.infDist x A := Metric.infDist_nonneg
      have hb : 0 ≤ Metric.infDist x B := Metric.infDist_nonneg
      positivity
    have he : 1-sep A B x=(Metric.infDist x B+1)/(Metric.infDist x A+Metric.infDist x B+2) := by
      unfold sep
      field_simp [ne_of_gt hp]
      ring
    rw [he]
    apply (div_lt_iff₀ hp).mpr
    rw [Metric.infDist_zero_of_mem hx]
    have hh := (div_lt_iff₀ hε).mp (hR x hfar)
    rw [Metric.infDist_zero_of_mem hx] at hh
    nlinarith

#print axioms distance_sum_grows
#print axioms ratio_bound
#print axioms higson_separator
end HigsonCertificates
