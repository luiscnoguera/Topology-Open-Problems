import Mathlib

/-! The interval interpolation bridge for P1144 endpoint relations.
Continuity and compact graph convergence are addressed in the manuscript. -/

namespace P1144Endpoints

variable {T X : Type*} [LinearOrder T]

/-- Reconstruct the unique ordered section once every intermediate slice
factors the endpoint pair and arrivals at a fixed time are unique. -/
theorem reconstruct_interval (R : X → X → Prop) (time : X → T)
    (trans : Transitive R)
    (unique : ∀ {x y z}, R x y → R x z → time y = time z → y = z)
    (factor : ∀ {x y}, R x y → ∀ t ∈ Set.Icc (time x) (time y),
      ∃ z, time z = t ∧ R x z ∧ R z y)
    {a b : X} (hab : R a b) :
    ∃ sectionMap : Set.Icc (time a) (time b) → X,
      (∀ t, time (sectionMap t) = t.val) ∧
      (∀ s t, s ≤ t → R (sectionMap s) (sectionMap t)) ∧
      (∀ t x, time x = t.val → R a x → x = sectionMap t) := by
  classical
  have existsPoint (t : Set.Icc (time a) (time b)) :
      ∃ z, time z = t.val ∧ R a z ∧ R z b := factor hab t.val t.property
  choose f ht haf hfb using existsPoint
  refine ⟨f,ht,?_,?_⟩
  · intro s t hst
    have ht' : t.val ∈ Set.Icc (time (f s)) (time b) :=
      ⟨by rw [ht s]; exact hst,t.property.2⟩
    obtain ⟨z,hz,hsz,_⟩ := factor (hfb s) t.val ht'
    have he := unique (trans (haf s) hsz) (haf t) (hz.trans (ht t).symm)
    exact he ▸ hsz
  · intro t x hx hax
    exact unique hax (haf t) (hx.trans (ht t).symm)

/-- Equality of time cannot coexist with two distinct graph values when
all ordered pairs of candidate graph points satisfy the endpoint test. -/
theorem graph_fibers_unique (R : X → X → Prop) (time : X → T) (S : Set X)
    (sameTime : ∀ x y, R x y → time x = time y → x = y)
    (orderedPairs : ∀ x ∈ S, ∀ y ∈ S, time x ≤ time y → R x y) :
    Set.InjOn time S := by
  intro x hx y hy he
  exact sameTime x y (orderedPairs x hx y hy he.le) he

/-- Every nondecreasing list of requested times has a coherent chain of
choices. Adding a new requested time uses only factorization to the
original terminal endpoint. -/
theorem chain_of_schedule (R : X → X → Prop) (time : X → T)
    (factor : ∀ {x y}, R x y → ∀ t ∈ Set.Icc (time x) (time y),
      ∃ z, time z = t ∧ R x z ∧ R z y)
    {a b : X} (hab : R a b) (schedule : ℕ → T)
    (hfirst : schedule 0 = time a) (hm : Monotone schedule)
    (hbound : ∀ n, schedule n ≤ time b) :
    ∃ seq : ℕ → X, (∀ n, time (seq n) = schedule n) ∧
      (∀ n, R (seq n) (seq (n+1))) ∧ seq 0 = a := by
  classical
  have pick (n : ℕ) (x : {x : X // time x = schedule n ∧ R x b}) :
      ∃ y : {y : X // time y = schedule (n+1) ∧ R y b}, R x.val y.val := by
    obtain ⟨z,hz,hxz,hzb⟩ := factor x.property.2 (schedule (n+1))
      ⟨by rw [x.property.1]; exact hm (Nat.le_succ n), hbound (n+1)⟩
    exact ⟨⟨z,hz,hzb⟩,hxz⟩
  let seq : (n : ℕ) → {x : X // time x = schedule n ∧ R x b} :=
    Nat.rec ⟨a,hfirst.symm,hab⟩ (fun n x => (pick n x).choose)
  refine ⟨fun n => (seq n).val,fun n => (seq n).property.1,?_,rfl⟩
  intro n
  exact (pick n (seq n)).choose_spec

/-- The closure of an ordered sample chain still satisfies the two-point
test. Passing through the symmetric closed relation handles ties
without making a continuity assumption on the order comparisons. -/
theorem closure_chain {Y : Type*} [TopologicalSpace Y] (R : Y → Y → Prop)
    (time : Y → T) (S : Set Y)
    (closedR : IsClosed {p : Y × Y | R p.1 p.2})
    (monotoneR : ∀ x y, R x y → time x ≤ time y)
    (sameTime : ∀ x y, R x y → time x = time y → x = y)
    (orderedPairs : ∀ x ∈ S, ∀ y ∈ S, time x ≤ time y → R x y) :
    ∀ x ∈ closure S, ∀ y ∈ closure S, time x ≤ time y → R x y := by
  let C : Set (Y × Y) := {p | R p.1 p.2} ∪ {p | R p.2 p.1}
  have closedC : IsClosed C := closedR.union (closedR.preimage continuous_swap)
  have hsub : S ×ˢ S ⊆ C := by
    intro p hp
    rcases le_total (time p.1) (time p.2) with h | h
    · exact Or.inl (orderedPairs _ hp.1 _ hp.2 h)
    · exact Or.inr (orderedPairs _ hp.2 _ hp.1 h)
  intro x hx y hy ht
  have hxy : (x,y) ∈ closure (S ×ˢ S) := by
    rw [closure_prod_eq]
    exact ⟨hx,hy⟩
  have he := closure_minimal hsub closedC hxy
  rcases he with he | he
  · exact he
  · have eq := sameTime y x he (le_antisymm (monotoneR y x he) ht)
    subst y
    exact he

#print axioms closure_chain
#print axioms chain_of_schedule
#print axioms reconstruct_interval
#print axioms graph_fibers_unique
end P1144Endpoints

/-! Refinement and descent obstructions. See P1144-coherent-refinement.md.
The continuum compactness/extension proof is written, not formalized here. -/
namespace P1144Refinement

def FirstStep (a b : Bool) : Prop :=
  a = b ∨ a = false ∧ b = true

def SecondStep (a b : Bool) : Prop :=
  a = b ∨ a = true ∧ b = false

/-- Every pair of coarse labels has an intermediate witness. -/
theorem every_coarse_pair_factors (a b : Bool) :
    ∃ m, FirstStep a m ∧ SecondStep m b := by
  cases a <;> cases b <;> exact ⟨true, by simp [FirstStep], by simp [SecondStep]⟩

/-- Both short relations have a simultaneous identity matching. -/
theorem identity_matches_both (a : Bool) :
    FirstStep a a ∧ SecondStep a a := ⟨Or.inl rfl, Or.inl rfl⟩

theorem first_injective_forces_identity (f : Bool → Bool)
    (hinj : Function.Injective f) (h : ∀ a, FirstStep a (f a)) :
    ∀ a, f a = a := by
  have ht : f true = true := by
    rcases h true with he | he
    · exact he.symm
    · cases he.1
  have hf : f false = false := by
    cases hval : f false with
    | false => rfl
    | true =>
      have he : false = true := hinj (hval.trans ht.symm)
      cases he
  intro a
  cases a
  · exact hf
  · exact ht

/-- The coarse swap is allowed, but does not refine to injective short
choices. In fact injectivity of the FIRST short choice already fails. -/
theorem swap_no_injective_refinement :
    ¬ ∃ f g : Bool → Bool, Function.Injective f ∧
      (∀ a, FirstStep a (f a)) ∧ (∀ a, SecondStep a (g a)) ∧
      (∀ a, g (f a) = !a) := by
  rintro ⟨f,g,hinj,hf,hg,hcomp⟩
  have h0 := first_injective_forces_identity f hinj hf false
  have hc : g false = true := by simpa [h0] using hcomp false
  have hs := hg false
  rw [hc] at hs
  simp [SecondStep] at hs

/-- Pairwise menu compatibility need not admit one simultaneous choice. -/
theorem pairwise_menu :
    ∀ i j : Fin 3, ∃ x : Fin 3, x ≠ i ∧ x ≠ j := by decide

theorem no_triple_menu :
    ¬ ∃ x : Fin 3, ∀ i : Fin 3, x ≠ i := by
  rintro ⟨x,hx⟩
  exact hx x rfl

/-- A common modulus transfers vanishing start error into vanishing
endpoint error, along one fixed sequence. -/
theorem vanishing_through_modulus (d e : ℕ → ℝ)
    (hd : ∀ δ > 0, ∃ N : ℕ, ∀ n ≥ N, d n < δ)
    (hm : ∀ ε > 0, ∃ δ > 0, ∀ n, d n < δ → e n < ε) :
    ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, e n < ε := by
  intro ε hε
  obtain ⟨δ,hδ,hmod⟩ := hm ε hε
  obtain ⟨N,hN⟩ := hd δ hδ
  exact ⟨N, fun n hn => hmod n (hN n hn)⟩

/-- The common-modulus bridge rules out two different limit arrivals.
The three convergence hypotheses use explicit metric error budgets. -/
theorem unique_limit_arrival {X : Type*} [MetricSpace X]
    (a b : ℕ → X) (x y : X) (startError : ℕ → ℝ)
    (ha : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, dist (a n) x < ε)
    (hb : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, dist (b n) y < ε)
    (hd : ∀ δ > 0, ∃ N : ℕ, ∀ n ≥ N, startError n < δ)
    (hm : ∀ ε > 0, ∃ δ > 0, ∀ n,
      startError n < δ → dist (a n) (b n) < ε) :
    x = y := by
  by_contra hxy
  have hp : 0 < dist x y := dist_pos.mpr hxy
  have he : 0 < dist x y / 3 := by linarith
  obtain ⟨Na,hNa⟩ := ha (dist x y / 3) he
  obtain ⟨Nb,hNb⟩ := hb (dist x y / 3) he
  obtain ⟨Nc,hNc⟩ := vanishing_through_modulus startError
    (fun n => dist (a n) (b n)) hd hm (dist x y / 3) he
  let n := max Na (max Nb Nc)
  have h1 := hNa n (le_max_left Na (max Nb Nc))
  have h2 := hNb n (le_trans (le_max_left Nb Nc) (le_max_right Na (max Nb Nc)))
  have h3 := hNc n (le_trans (le_max_right Nb Nc) (le_max_right Na (max Nb Nc)))
  have ht := dist_triangle x (a n) y
  rw [dist_comm x (a n)] at ht
  have ht' := dist_triangle (a n) (b n) y
  linarith

#print axioms every_coarse_pair_factors
#print axioms identity_matches_both
#print axioms first_injective_forces_identity
#print axioms swap_no_injective_refinement
#print axioms pairwise_menu
#print axioms no_triple_menu
#print axioms vanishing_through_modulus
#print axioms unique_limit_arrival
end P1144Refinement

/-! Stagewise transported budgets. The continuum gluing is written. -/
namespace P1144TransportBudget

theorem finite_label_budget {X : Type*} [PseudoMetricSpace X]
    (x : ℕ → X) (e : ℕ → ℝ)
    (h : ∀ k, dist (x k) (x (k+1)) ≤ 2 * e k) (n : ℕ) :
    dist (x 0) (x n) ≤ 2 * ∑ k ∈ Finset.range n, e k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have ht := dist_triangle (x 0) (x n) (x (n+1))
    linarith [h n]

theorem same_step_budget {X : Type*} [PseudoMetricSpace X]
    (a b c : X) (e : ℝ)
    (ha : dist a c ≤ e) (hb : dist b c ≤ e) :
    dist a b ≤ 2 * e := by
  have ht := dist_triangle a c b
  rw [dist_comm c b] at ht
  linarith

theorem coarse_dependence_budget {X : Type*} [PseudoMetricSpace X]
    (x y x' y' : X) (a ε : ℝ)
    (hx : dist x x' ≤ a) (hy : dist y y' ≤ a)
    (hstart : dist x y < ε / 2) (hsmall : 4*a < ε) :
    dist x' y' < ε := by
  have h1 := dist_triangle x' x y'
  rw [dist_comm x' x] at h1
  have h2 := dist_triangle x y y'
  linarith

theorem opposite_translation_budget (s t displacement ep em : ℝ)
    (hp : |displacement - (t-s)| ≤ ep)
    (hm : |displacement + (t-s)| ≤ em) :
    2*(t-s) ≤ ep+em := by
  have h1 := neg_le_of_abs_le hp
  have h2 := le_of_abs_le hm
  linarith

#print axioms finite_label_budget
#print axioms same_step_budget
#print axioms coarse_dependence_budget
#print axioms opposite_translation_budget
end P1144TransportBudget

/-! Finite cocycle correction: metric kernels only. -/
namespace P1144CocycleCorrection

theorem transition_budget {X : Type*} [PseudoMetricSpace X]
    (T H : X → X) (x : X) (δ α : ℝ)
    (ht : dist (T (H x)) (H x) ≤ δ)
    (hh : dist (H x) x ≤ α) :
    dist (T (H x)) x ≤ δ + α :=
  (dist_triangle _ _ _).trans (add_le_add ht hh)

theorem protected_transport_budget {X Y : Type*} [PseudoMetricSpace Y]
    (P Q : X → Y) (F H : X → X) (x : X) (e : ℝ)
    (hcomm : ∀ z, P (F z) = Q z)
    (hshift : dist (Q (H x)) (Q x) ≤ e) :
    dist (P (F (H x))) (Q x) ≤ e := by
  rw [hcomm]
  exact hshift

theorem quadratic_not_cone (a c : ℝ) (ha : 0 < a) :
    ¬ (a * (1/2 : ℝ)^2 = a*c*(1/2) ∧ a = a*c) := by
  rintro ⟨h1,h2⟩
  nlinarith

#print axioms transition_budget
#print axioms protected_transport_budget
#print axioms quadratic_not_cone
end P1144CocycleCorrection

/-! Trajectory observation and exact-chain countertest kernels. -/
namespace P1144TrajectoryMetric

theorem observation_error {X : Type*} [PseudoMetricSpace X]
    (a b c d : X) (w E : ℝ)
    (h1 : dist a c ≤ w) (h2 : dist c d ≤ E)
    (h3 : dist d b ≤ w) :
    dist a b ≤ E + 2*w := by
  have h4 := dist_triangle a c b
  have h5 := dist_triangle c d b
  linarith

theorem evaluated_budget {A X : Type*} [PseudoMetricSpace A] [PseudoMetricSpace X]
    (F : A → X) (hF : ∀ a b, dist (F a) (F b) ≤ dist a b)
    (a b : A) (E : ℝ) (h : dist a b ≤ E) :
    dist (F a) (F b) ≤ E :=
  (hF a b).trans h

theorem shear_barrier (y : ℝ) :
    1/2 ≤ max |y| |y+1| := by
  have h1 : -max |y| |y+1| ≤ y := by
    have h := neg_le_of_abs_le (le_max_left |y| |y+1|)
    exact h
  have h2 : y+1 ≤ max |y| |y+1| :=
    le_of_abs_le (le_max_right |y| |y+1|)
  linarith

theorem exact_gap_drift (n : ℕ) :
    (2 : ℝ)^n * (2 * ((2 : ℝ)^(n+1))⁻¹) = 1 := by
  rw [pow_succ]
  have h : (2 : ℝ)^n ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp

#print axioms observation_error
#print axioms evaluated_budget
#print axioms shear_barrier
#print axioms exact_gap_drift
end P1144TrajectoryMetric

namespace P1144PhysicalIncrement

theorem physical_error_step {X : Type*} [PseudoMetricSpace X]
    (B : X → X) (x y z : X) (L E eta : ℝ)
    (hL : 0 ≤ L) (h : dist x y ≤ E)
    (hB : dist (B x) (B y) ≤ (1+L)*dist x y)
    (hstep : dist z (B x) ≤ eta) :
    dist z (B y) ≤ (1+L)*E+eta := by
  have hmul := mul_le_mul_of_nonneg_left h (show 0 ≤ 1+L by linarith)
  have ht := dist_triangle z (B x) (B y)
  linarith

#print axioms physical_error_step
end P1144PhysicalIncrement
