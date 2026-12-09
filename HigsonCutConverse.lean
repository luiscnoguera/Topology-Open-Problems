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


namespace HigsonCertificates
section Converse
variable {X : Type u} [MetricSpace X]

theorem slow_separation_converse (o : X) (A B : Set X) (f : X → ℝ)
    (hf : Slow o f) (ha : Vanishes o A f)
    (hb : Vanishes o B (fun x => 1-f x)) : AsymSeparated o A B := by
  intro r
  obtain ⟨R,hR⟩ := hf (max r 0) (1/4) (le_max_right _ _) (by norm_num)
  obtain ⟨S,hS⟩ := ha (1/4) (by norm_num)
  obtain ⟨T,hT⟩ := hb (1/4) (by norm_num)
  refine ⟨max R (max S T),?_⟩
  intro a haA b hbB hra hrb
  by_contra! hdist
  have h1 := abs_lt.mp (hR a b ((le_max_left R (max S T)).trans hra)
    (hdist.trans (le_max_left r 0)))
  have h2 := abs_lt.mp (hS a haA ((le_max_left S T).trans ((le_max_right R (max S T)).trans hra)))
  have h3 := abs_lt.mp (hT b hbB ((le_max_right S T).trans ((le_max_right R (max S T)).trans hrb)))
  change -(1/4:ℝ) < 1-f b ∧ 1-f b < 1/4 at h3
  linarith

theorem asymSeparated_iff_separator (o : X) (A B : Set X)
    (hA : A.Nonempty) (hB : B.Nonempty) :
    AsymSeparated o A B ↔ ∃ f : X → ℝ,
      Continuous f ∧ (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧
        Slow o f ∧ Vanishes o A f ∧ Vanishes o B (fun x => 1-f x) := by
  constructor
  · intro h
    exact ⟨sep A B,higson_separator o A B hA hB h⟩
  · rintro ⟨f,_,_,hf,ha,hb⟩
    exact slow_separation_converse o A B f hf ha hb

theorem middle_crossing (g : ℕ → ℝ) (n : ℕ)
    (h0 : g 0 < 1/4) (hn : 3/4 < g n)
    (hstep : ∀ k < n, |g (k+1)-g k| < 1/4) :
    ∃ k ≤ n, 1/4 ≤ g k ∧ g k ≤ 3/4 := by
  induction n with
  | zero => linarith
  | succ n ih =>
    by_cases hn' : 3/4 < g n
    · obtain ⟨k,hk,hg⟩ := ih hn' (fun k hk => hstep k (hk.trans (Nat.lt_succ_self n)))
      exact ⟨k,hk.trans (Nat.le_succ n),hg⟩
    · have h := (abs_lt.mp (hstep n (Nat.lt_succ_self n))).2
      exact ⟨n,Nat.le_succ n,by linarith,le_of_not_gt hn'⟩

/-- A slowly oscillating separator gives a fixed middle strip meeting
every bounded-step chain between the far tails, provided the chain
stays outside a sufficiently large ball. -/
theorem asymptotic_chain_cut (o : X) (A B : Set X) (f : X → ℝ)
    (hf : Slow o f) (ha : Vanishes o A f)
    (hb : Vanishes o B (fun x => 1-f x)) (r : ℝ) (hr : 0 ≤ r) :
    ∃ R : ℝ, ∀ (n : ℕ) (x : ℕ → X),
      x 0 ∈ A → x n ∈ B →
      (∀ k ≤ n, R ≤ dist o (x k)) →
      (∀ k < n, dist (x k) (x (k+1)) ≤ r) →
      ∃ k ≤ n, 1/4 ≤ f (x k) ∧ f (x k) ≤ 3/4 := by
  obtain ⟨R,hR⟩ := hf r (1/4) hr (by norm_num)
  obtain ⟨S,hS⟩ := ha (1/4) (by norm_num)
  obtain ⟨T,hT⟩ := hb (1/4) (by norm_num)
  refine ⟨max R (max S T),?_⟩
  intro n x hx0 hxn hfar hstep
  have h0 := (abs_lt.mp (hS (x 0) hx0
    ((le_max_left S T).trans ((le_max_right R (max S T)).trans (hfar 0 (Nat.zero_le n)))))).2
  have hn := (abs_lt.mp (hT (x n) hxn
    ((le_max_right S T).trans ((le_max_right R (max S T)).trans (hfar n le_rfl))))).2
  change 1-f (x n) < 1/4 at hn
  apply middle_crossing (fun k => f (x k)) n h0 (by dsimp; linarith)
  intro k hk
  rw [abs_sub_comm]
  exact hR _ _ ((le_max_left R (max S T)).trans (hfar k hk.le)) (hstep k hk)

end Converse

section TraceAudit
variable {K : Type u} [TopologicalSpace K]

/-- If the boundary is closed, the complement can be removed by one
open set with empty trace. This is a diagnostic for definitions
that constrain only the trace of a removed open set. -/
theorem empty_trace_removal (B : Set K) (hB : IsClosed B)
    (X : Set K) (hX : X ⊆ Bᶜ) :
    ∃ V : Set K, IsOpen V ∧ X \ V = ∅ ∧ V ∩ B = ∅ := by
  refine ⟨Bᶜ,hB.isOpen_compl,?_,?_⟩
  · exact Set.diff_eq_empty.mpr hX
  · exact Set.compl_inter_self B

/-- The same phenomenon persists even if a nonempty prescribed open
trace is demanded. -/
theorem prescribed_trace_removal (B : Set K) (hB : IsClosed B)
    (X : Set K) (hX : X ⊆ Bᶜ) (U : Set K) (hU : IsOpen U) :
    ∃ V : Set K, IsOpen V ∧ X \ V = ∅ ∧ V ∩ B = U ∩ B := by
  refine ⟨Bᶜ ∪ U,hB.isOpen_compl.union hU,?_,?_⟩
  · apply Set.diff_eq_empty.mpr
    exact hX.trans Set.subset_union_left
  · ext x
    simp only [Set.mem_inter_iff,Set.mem_union,Set.mem_compl_iff]
    tauto

/-- A genuine residual-trace condition must also provide the reverse
inclusion; the inclusion below follows merely from openness. -/
theorem residual_trace_subset (B X V : Set K) (hV : IsOpen V) :
    closure (X \ V) ∩ B ⊆ B \ V := by
  have h : closure (X \ V) ⊆ Vᶜ :=
    closure_minimal (fun x hx => hx.2) hV.isClosed_compl
  intro x hx
  exact ⟨hx.2,h hx.1⟩

end TraceAudit
#print axioms asymSeparated_iff_separator
#print axioms asymptotic_chain_cut
#print axioms prescribed_trace_removal
#print axioms residual_trace_subset
end HigsonCertificates
