import P1004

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


namespace HigsonCertificates
section ZeroObstruction
variable {X : Type u} [MetricSpace X]

/-- Arbitrarily large endpoint distances of bounded-step chains,
even after deleting any fixed ball. -/
def BadFar (o : X) (r : ℝ) : Prop :=
  ∀ R D : ℝ, ∃ (n : ℕ) (x : ℕ → X),
    (∀ k ≤ n, R ≤ dist o (x k)) ∧
    (∀ k < n, dist (x k) (x (k+1)) ≤ r) ∧
    D < dist (x 0) (x n)

def BoundedMiddle (o : X) (f : X → ℝ) : Prop :=
  ∃ R : ℝ, ∀ x : X, 1/4 ≤ f x → f x ≤ 3/4 → dist o x ≤ R

/-- A sequence of bad far chains can be chosen in mutually separated
radial shells. Its two endpoint sets are asymptotically disjoint. -/
theorem badFar_endpoints (o : X) (r : ℝ) (h : BadFar o r) :
    ∃ (A B : Set X), A.Nonempty ∧ B.Nonempty ∧ AsymSeparated o A B ∧
      ∀ R : ℝ, ∃ (n : ℕ) (x : ℕ → X),
        x 0 ∈ A ∧ x n ∈ B ∧
        (∀ k ≤ n, R ≤ dist o (x k)) ∧
        (∀ k < n, dist (x k) (x (k+1)) ≤ r) := by
  classical
  choose n x hfar hstep hdist using h
  let t : ℕ → ℝ := Nat.rec 0 (fun k T =>
    max (dist o (x T k 0)) (dist o (x T k (n T k)))+(k:ℝ)+1)
  let a (k : ℕ) := x (t k) k 0
  let b (k : ℕ) := x (t k) k (n (t k) k)
  have hfa (k : ℕ) : t k ≤ dist o (a k) := hfar _ _ 0 (Nat.zero_le _)
  have hfb (k : ℕ) : t k ≤ dist o (b k) := hfar _ _ _ le_rfl
  have ht (k : ℕ) : t (k+1)=max (dist o (a k)) (dist o (b k))+(k:ℝ)+1 := rfl
  have hta (k : ℕ) : dist o (a k)+(k:ℝ)+1 ≤ t (k+1) := by
    rw [ht]
    linarith [le_max_left (dist o (a k)) (dist o (b k))]
  have htb (k : ℕ) : dist o (b k)+(k:ℝ)+1 ≤ t (k+1) := by
    rw [ht]
    linarith [le_max_right (dist o (a k)) (dist o (b k))]
  have hmono : Monotone t := by
    apply monotone_nat_of_le_succ
    intro k
    linarith [hfa k,hta k,Nat.cast_nonneg (α := ℝ) k]
  have htk (k : ℕ) : (k:ℝ) ≤ t k := by
    induction k with
    | zero =>
      change (0:ℝ) ≤ 0
      exact le_rfl
    | succ k ih =>
      push_cast
      linarith [hfa k,hta k,Nat.cast_nonneg (α := ℝ) k]
  refine ⟨Set.range a,Set.range b,⟨a 0,0,rfl⟩,⟨b 0,0,rfl⟩,?_,?_⟩
  · intro q
    obtain ⟨K,hK⟩ := exists_nat_gt q
    refine ⟨t K,?_⟩
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ hi hj
    have hiK : K ≤ i := by
      by_contra hnot
      have hh : i < K := Nat.lt_of_not_ge hnot
      have hm : t (i+1) ≤ t K := hmono (Nat.succ_le_of_lt hh)
      linarith [hta i,Nat.cast_nonneg (α := ℝ) i]
    have hjK : K ≤ j := by
      by_contra hnot
      have hh : j < K := Nat.lt_of_not_ge hnot
      have hm : t (j+1) ≤ t K := hmono (Nat.succ_le_of_lt hh)
      linarith [htb j,Nat.cast_nonneg (α := ℝ) j]
    rcases lt_trichotomy i j with hij | hij | hji
    · have h1 := hmono (Nat.succ_le_of_lt hij)
      have h2 := dist_triangle o (a i) (b j)
      have h3 : (K:ℝ) ≤ (i:ℝ) := by exact_mod_cast hiK
      linarith [hta i,hfb j]
    · subst j
      have h1 : (i:ℝ) < dist (a i) (b i) := hdist _ _
      have h2 : (K:ℝ) ≤ (i:ℝ) := by exact_mod_cast hiK
      linarith
    · have h1 := hmono (Nat.succ_le_of_lt hji)
      have h2 := dist_triangle o (b j) (a i)
      rw [dist_comm (b j) (a i)] at h2
      have h3 : (K:ℝ) ≤ (j:ℝ) := by exact_mod_cast hjK
      linarith [htb j,hfa i]
  · intro R
    obtain ⟨k,hk⟩ := exists_nat_gt R
    refine ⟨n (t k) k,x (t k) k,⟨k,rfl⟩,⟨k,rfl⟩,?_,hstep _ _⟩
    intro i hi
    exact hk.le.trans ((htk k).trans (hfar _ _ i hi))

/-- Bounded middle strips for every asymptotically disjoint pair
exclude the far-chain obstruction at every fixed scale. -/
theorem bounded_middle_excludes_badFar (o : X)
    (hcut : ∀ A B : Set X, A.Nonempty → B.Nonempty → AsymSeparated o A B →
      ∃ f : X → ℝ, Slow o f ∧ Vanishes o A f ∧
        Vanishes o B (fun x => 1-f x) ∧ BoundedMiddle o f)
    (r : ℝ) (hr : 0 ≤ r) : ¬ BadFar o r := by
  intro h
  obtain ⟨A,B,hA,hB,hsep,hchain⟩ := badFar_endpoints o r h
  obtain ⟨f,hf,ha,hb,T,hT⟩ := hcut A B hA hB hsep
  obtain ⟨R,hR⟩ := asymptotic_chain_cut o A B f hf ha hb r hr
  obtain ⟨n,x,hx0,hxn,hfar,hstep⟩ := hchain (max R T+1)
  have hfar' (k : ℕ) (hk : k ≤ n) : R ≤ dist o (x k) := by
    linarith [hfar k hk,le_max_left R T]
  obtain ⟨k,hk,hlo,hhi⟩ := hR n x hx0 hxn hfar' hstep
  linarith [hfar k hk,hT (x k) hlo hhi,le_max_right R T]

end ZeroObstruction
#print axioms badFar_endpoints
#print axioms bounded_middle_excludes_badFar
end HigsonCertificates


namespace HigsonCertificates
section ZeroCover
variable {X : Type u} [MetricSpace X]

def ChainBound (r : ℝ) : Prop :=
  ∃ D : ℝ, ∀ (n : ℕ) (x : ℕ → X),
    (∀ k < n, dist (x k) (x (k+1)) ≤ r) → dist (x 0) (x n) ≤ D

theorem chain_start_bound (o : X) (r R D : ℝ) (hr : 0 ≤ r)
    (hfar : ∀ (n : ℕ) (x : ℕ → X),
      (∀ k ≤ n, R ≤ dist o (x k)) →
      (∀ k < n, dist (x k) (x (k+1)) ≤ r) → dist (x 0) (x n) ≤ D)
    (n : ℕ) (x : ℕ → X)
    (hstep : ∀ k < n, dist (x k) (x (k+1)) ≤ r)
    (hhit : ∃ k ≤ n, dist o (x k) < R) :
    dist o (x 0) ≤ R+r+max D 0 := by
  classical
  have hs := Nat.find_spec hhit
  cases hj : Nat.find hhit with
  | zero =>
    rw [hj] at hs
    linarith [le_max_right D 0]
  | succ j =>
    rw [hj] at hs
    have hp (k : ℕ) (hk : k ≤ j) : R ≤ dist o (x k) := by
      by_contra hn
      have hm := Nat.find_min' hhit (show k ≤ n ∧ dist o (x k) < R from
        ⟨by omega,lt_of_not_ge hn⟩)
      omega
    have hd := hfar j x hp (fun k hk => hstep k (by omega))
    have ht := dist_triangle o (x (j+1)) (x j)
    rw [dist_comm (x (j+1)) (x j)] at ht
    have ht' := dist_triangle o (x j) (x 0)
    rw [dist_comm (x j) (x 0)] at ht'
    linarith [hstep j (by omega),le_max_left D 0]

theorem chainBound_of_not_badFar (o : X) (r : ℝ) (hr : 0 ≤ r)
    (h : ¬ BadFar o r) : ChainBound (X := X) r := by
  classical
  unfold BadFar at h
  push_neg at h
  obtain ⟨R,D,hD⟩ := h
  have hfar (n : ℕ) (x : ℕ → X)
      (hf : ∀ k ≤ n, R ≤ dist o (x k))
      (hs : ∀ k < n, dist (x k) (x (k+1)) ≤ r) : dist (x 0) (x n) ≤ D := by
    exact hD n x hf hs
  refine ⟨max D (2*(R+r+max D 0)),?_⟩
  intro n x hstep
  by_cases hh : ∀ k ≤ n, R ≤ dist o (x k)
  · exact (hfar n x hh hstep).trans (le_max_left _ _)
  · push_neg at hh
    have ha := chain_start_bound o r R D hr hfar n x hstep hh
    let y : ℕ → X := fun k => x (n-k)
    have hrev (k : ℕ) (hk : k < n) : dist (y k) (y (k+1)) ≤ r := by
      dsimp [y]
      have he : n-k=(n-(k+1))+1 := by omega
      rw [he,dist_comm]
      exact hstep _ (by omega)
    have hyhit : ∃ k ≤ n, dist o (y k) < R := by
      obtain ⟨k,hk,hd⟩ := hh
      refine ⟨n-k,by omega,?_⟩
      dsimp [y]
      rwa [show n-(n-k)=k by omega]
    have hb := chain_start_bound o r R D hr hfar n y hrev hyhit
    have hb' : dist o (x n) ≤ R+r+max D 0 := by simpa [y] using hb
    have ht := dist_triangle (x 0) o (x n)
    rw [dist_comm (x 0) o] at ht
    linarith [le_max_right D (2*(R+r+max D 0))]

def Reach (r : ℝ) (a b : X) : Prop :=
  Relation.ReflTransGen (fun x y : X => dist x y ≤ r) a b

theorem reach_symm {r : ℝ} {a b : X} (h : Reach r a b) : Reach r b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    apply Relation.ReflTransGen.trans _ ih
    apply Relation.ReflTransGen.single
    rwa [dist_comm]

theorem reach_sequence {r : ℝ} {a b : X} (h : Reach r a b) :
    ∃ (n : ℕ) (x : ℕ → X), x 0=a ∧ x n=b ∧
      ∀ k < n, dist (x k) (x (k+1)) ≤ r := by
  induction h with
  | refl => exact ⟨0,fun _ => a,rfl,rfl,fun k hk => by omega⟩
  | @tail b c _ hstep ih =>
    obtain ⟨n,x,h0,hn,hs⟩ := ih
    let y (k : ℕ) := if k ≤ n then x k else c
    refine ⟨n+1,y,by simpa [y] using h0,by simp [y],?_⟩
    intro k hk
    by_cases hkn : k < n
    · have h1 : k ≤ n := by omega
      have h2 : k+1 ≤ n := by omega
      simpa only [y,if_pos h1,if_pos h2] using hs k hkn
    · have he : k=n := by omega
      subst k
      simpa [y,hn] using hstep

def component (r : ℝ) (a : X) : Set X := {x | Reach r a x}

theorem component_eq {r : ℝ} {a b : X} (h : Reach r a b) :
    component r a = component r b := by
  ext x
  constructor
  · intro hx
    exact (reach_symm h).trans hx
  · intro hx
    exact h.trans hx

theorem good_singleton_of_chainBound (r : ℕ) (h : ChainBound (X := X) (r:ℝ)) :
    P1004.Good X {r} := by
  obtain ⟨D,hD⟩ := h
  let F : ℕ → Set (Set X) := fun _ => Set.range (component (r:ℝ))
  refine ⟨F,?_,?_,?_⟩
  · intro k hk
    refine ⟨D,?_⟩
    rintro _ ⟨a,rfl⟩ x hx y hy
    have hxy : Reach (r:ℝ) x y := (reach_symm hx).trans hy
    obtain ⟨n,z,h0,hn,hs⟩ := reach_sequence hxy
    rw [← h0,← hn]
    exact hD n z hs
  · intro k hk
    have he : k=r := Finset.mem_singleton.mp hk
    subst k
    rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ hne x hx y hy
    by_contra hlt
    have hxy : Reach (r:ℝ) x y := Relation.ReflTransGen.single (le_of_lt (lt_of_not_ge hlt))
    have hab : Reach (r:ℝ) a b := hx.trans (hxy.trans (reach_symm hy))
    exact hne (component_eq hab)
  · intro x
    exact ⟨r,Finset.mem_singleton_self _,component (r:ℝ) x,⟨x,rfl⟩,Relation.ReflTransGen.refl⟩

/-- The bounded-middle separator hypothesis implies the standard
one-color covering property at every integral scale. -/
theorem bounded_middle_good_singletons (o : X)
    (hcut : ∀ A B : Set X, A.Nonempty → B.Nonempty → AsymSeparated o A B →
      ∃ f : X → ℝ, Slow o f ∧ Vanishes o A f ∧
        Vanishes o B (fun x => 1-f x) ∧ BoundedMiddle o f) :
    ∀ r : ℕ, P1004.Good X {r} := by
  intro r
  exact good_singleton_of_chainBound r
    (chainBound_of_not_badFar o r (by positivity) (bounded_middle_excludes_badFar o hcut r (by positivity)))

end ZeroCover
#print axioms chainBound_of_not_badFar
#print axioms good_singleton_of_chainBound
#print axioms bounded_middle_good_singletons
end HigsonCertificates


namespace HigsonCertificates
section ZeroCharacterization
variable {X : Type u} [MetricSpace X]

def FarBound (o : X) (r R D : ℝ) : Prop :=
  ∀ (n : ℕ) (x : ℕ → X),
    (∀ k ≤ n, R ≤ dist o (x k)) →
    (∀ k < n, dist (x k) (x (k+1)) ≤ r) →
    dist (x 0) (x n) ≤ D

def ChainBound (r : ℝ) : Prop :=
  ∃ D : ℝ, ∀ (n : ℕ) (x : ℕ → X),
    (∀ k < n, dist (x k) (x (k+1)) ≤ r) →
    dist (x 0) (x n) ≤ D

theorem farBound_of_not_badFar (o : X) (r : ℝ) (h : ¬ BadFar o r) :
    ∃ R D : ℝ, FarBound o r R D := by
  classical
  unfold BadFar at h
  push_neg at h
  obtain ⟨R,D,h⟩ := h
  exact ⟨R,D,fun n x hfar hstep => h n x hfar hstep⟩

theorem endpoint_near (o : X) (r R D : ℝ) (hr : 0 ≤ r) (hD : 0 ≤ D)
    (hf : FarBound o r R D) (n : ℕ) (x : ℕ → X)
    (hs : ∀ k < n, dist (x k) (x (k+1)) ≤ r)
    (hnear : ∃ k ≤ n, dist o (x k) < R) :
    dist o (x 0) ≤ R+r+D := by
  classical
  let p (k : ℕ) : Prop := k ≤ n ∧ dist o (x k) < R
  have he : ∃ k, p k := hnear
  let j := Nat.find he
  have hj : p j := Nat.find_spec he
  have hprev : ∀ k < j, ¬ p k := fun k hk => Nat.find_min he hk
  cases hjj : j with
  | zero =>
    have hh := hj.2
    rw [hjj] at hh
    linarith
  | succ k =>
    have hk : k < n := by have hh := hj.1; rw [hjj] at hh; omega
    have htail : ∀ i ≤ k, R ≤ dist o (x i) := by
      intro i hi
      have hij : i < j := by omega
      have hin : i ≤ n := by omega
      exact le_of_not_gt (fun hd => hprev i hij ⟨hin,hd⟩)
    have hbound := hf k x htail (fun i hi => hs i (hi.trans hk))
    have h1 := dist_triangle o (x (k+1)) (x k)
    rw [dist_comm (x (k+1)) (x k)] at h1
    have h2 := dist_triangle o (x k) (x 0)
    rw [dist_comm (x k) (x 0)] at h2
    have h3 := hj.2
    rw [hjj] at h3
    linarith [hs k hk]

/-- If every far chain has bounded diameter at a fixed scale, then
every chain has uniformly bounded endpoint distance at that scale. -/
theorem chainBound_of_farBound (o : X) (r R D : ℝ) (hr : 0 ≤ r)
    (hD : 0 ≤ D) (hf : FarBound o r R D) : ChainBound (X := X) r := by
  refine ⟨max D (2*(R+r+D)),?_⟩
  intro n x hs
  by_cases hnear : ∃ k ≤ n, dist o (x k) < R
  · have h0 := endpoint_near o r R D hr hD hf n x hs hnear
    let y : ℕ → X := fun k => x (n-k)
    have hrev : ∀ k < n, dist (y k) (y (k+1)) ≤ r := by
      intro k hk
      have he : n-(k+1)+1 = n-k := by omega
      have hlt : n-(k+1)<n := by omega
      have hh := hs (n-(k+1)) hlt
      rw [he,dist_comm] at hh
      exact hh
    have hnear' : ∃ k ≤ n, dist o (y k) < R := by
      obtain ⟨k,hk,hd⟩ := hnear
      refine ⟨n-k,Nat.sub_le _ _,?_⟩
      dsimp [y]
      rwa [show n-(n-k)=k by omega]
    have h1 := endpoint_near o r R D hr hD hf n y hrev hnear'
    have h1' : dist o (x n) ≤ R+r+D := by simpa [y] using h1
    have h2 := dist_triangle (x 0) o (x n)
    rw [dist_comm (x 0) o] at h2
    exact (show dist (x 0) (x n) ≤ 2*(R+r+D) by linarith).trans (le_max_right _ _)
  · have hfar : ∀ k ≤ n, R ≤ dist o (x k) := by
      intro k hk
      exact le_of_not_gt (fun h => hnear ⟨k,hk,h⟩)
    exact (hf n x hfar hs).trans (le_max_left _ _)

theorem chainBound_of_bounded_middle (o : X)
    (hcut : ∀ A B : Set X, A.Nonempty → B.Nonempty → AsymSeparated o A B →
      ∃ f : X → ℝ, Slow o f ∧ Vanishes o A f ∧
        Vanishes o B (fun x => 1-f x) ∧ BoundedMiddle o f)
    (r : ℝ) (hr : 0 ≤ r) : ChainBound (X := X) r := by
  obtain ⟨R,D,hf⟩ := farBound_of_not_badFar o r
    (bounded_middle_excludes_badFar o hcut r hr)
  exact chainBound_of_farBound o r R (max D 0) hr (le_max_right _ _)
    (fun n x hfar hs => (hf n x hfar hs).trans (le_max_left _ _))

end ZeroCharacterization
#print axioms farBound_of_not_badFar
#print axioms chainBound_of_farBound
#print axioms chainBound_of_bounded_middle
end HigsonCertificates
