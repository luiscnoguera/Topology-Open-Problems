import Mathlib

/-! Finite Bernstein-row certificate for a convex box of coefficients.
The polynomial conversion, spatial cover and smooth flow are mathematical
crosswalks, not definitions of analytic isotopy in this file. -/
namespace AmbientHomotopyCertificate
open scoped BigOperators
set_option autoImplicit false
set_option warningAsError true

section Rows
variable {I : Type} [Fintype I]

def Box (l u g : I → ℝ) : Prop := ∀ i, l i ≤ g i ∧ g i ≤ u i
def eval (w g : I → ℝ) : ℝ := ∑ i, w i * g i
noncomputable def adverse (w l u : I → ℝ) (i : I) : ℝ :=
  if 0 ≤ w i then l i else u i
noncomputable def lowerRow (w l u : I → ℝ) : ℝ :=
  eval w (adverse w l u)

omit [Fintype I] in
theorem adverse_box (w l u : I → ℝ) (h : ∀ i, l i ≤ u i) :
    Box l u (adverse w l u) := by
  intro i
  by_cases hi : 0 ≤ w i
  · simp [adverse,hi,h i]
  · simp [adverse,hi,h i]

theorem lower_le (w l u g : I → ℝ) (hg : Box l u g) :
    lowerRow w l u ≤ eval w g := by
  unfold lowerRow eval
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : 0 ≤ w i
  · simpa [adverse,hi] using mul_le_mul_of_nonneg_left (hg i).1 hi
  · simpa [adverse,hi] using mul_le_mul_of_nonpos_left (hg i).2 (le_of_lt (lt_of_not_ge hi))

theorem strict_row_iff (w l u : I → ℝ) (h : ∀ i, l i ≤ u i) :
    (∀ g, Box l u g → 0 < eval w g) ↔ 0 < lowerRow w l u := by
  constructor
  · intro hall
    exact hall _ (adverse_box w l u h)
  · intro hl g hg
    exact hl.trans_le (lower_le w l u g hg)

def low (l f : I → ℝ) (r : I → Bool) (i : I) : ℝ := if r i then f i else l i
def high (u f : I → ℝ) (r : I → Bool) (i : I) : ℝ := if r i then f i else u i

omit [Fintype I] in
theorem tighten (l u f g : I → ℝ) (r : I → Bool) (hf : Box l u f) :
    Box (low l f r) (high u f r) g ↔
      Box l u g ∧ ∀ i, r i=true → g i=f i := by
  constructor
  · intro h
    constructor
    · intro i
      cases hr : r i with
      | false => simpa [low,high,hr] using h i
      | true =>
        have hh : f i≤g i ∧ g i≤f i := by simpa [low,high,hr] using h i
        rw [le_antisymm hh.2 hh.1]
        exact hf i
    · intro i hr
      have hh : f i≤g i ∧ g i≤f i := by simpa [low,high,hr] using h i
      exact le_antisymm hh.2 hh.1
  · rintro ⟨hg,ha⟩ i
    cases hr : r i with
    | false => simpa [low,high,hr] using hg i
    | true => simp [low,high,hr,ha i hr]

/-- For each box one alternative must work for the entire family, not
a possibly different direction for each coefficient completion. -/
def Good {T A J : Type} (alts : T → A → Prop) (rows : T → A → J → Prop)
    (w : T → A → J → I → ℝ) (l u : I → ℝ) : Prop :=
  ∀ t, ∃ a, alts t a ∧ ∀ j, rows t a j → 0 < lowerRow (w t a j) l u

theorem finite_criterion {T A J : Type} (alts : T → A → Prop)
    (rows : T → A → J → Prop) (w : T → A → J → I → ℝ)
    (l u f : I → ℝ) (r : I → Bool) (hf : Box l u f) :
    Good alts rows w (low l f r) (high u f r) ↔
      ∀ t, ∃ a, alts t a ∧ ∀ j, rows t a j →
        ∀ g, Box l u g → (∀ i, r i=true → g i=f i) → 0 < eval (w t a j) g := by
  have h : ∀ i, low l f r i ≤ high u f r i := by
    intro i
    cases hr : r i <;> simp [low,high,hr,(hf i).1.trans (hf i).2]
  constructor
  · intro hg t
    obtain ⟨a,ha,hr⟩ := hg t
    refine ⟨a,ha,?_⟩
    intro j hj g hbox hag
    exact (strict_row_iff _ _ _ h).mpr (hr j hj) g
      ((tighten l u f g r hf).mpr ⟨hbox,hag⟩)
  · intro hg t
    obtain ⟨a,ha,hr⟩ := hg t
    refine ⟨a,ha,?_⟩
    intro j hj
    apply (strict_row_iff _ _ _ h).mp
    intro g hbox
    obtain ⟨hb,hag⟩ := (tighten l u f g r hf).mp hbox
    exact hr j hj g hb hag

/-- A Bernstein partition of unity transports a common row margin. -/
theorem convex_margin (weights values : I → ℝ) (mu : ℝ)
    (hw : ∀ i, 0 ≤ weights i) (hs : ∑ i, weights i = 1)
    (hm : ∀ i, mu ≤ values i) :
    mu ≤ eval weights values := by
  calc
    mu = (∑ i, weights i)*mu := by rw [hs,one_mul]
    _ = ∑ i, weights i*mu := Finset.sum_mul _ _ _
    _ ≤ eval weights values := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hm i) (hw i)

theorem homotopy_margin (a b s mu : ℝ) (hs : 0≤s) (hs' : s≤1)
    (ha : mu≤a) (hb : mu≤b) : mu ≤ (1-s)*a+s*b := by
  have h₁ := mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hs')
  have h₂ := mul_le_mul_of_nonneg_left hb hs
  linarith
end Rows

section Search
variable {Q : Type}

def Within (x : Option ℕ) (budget : ℕ) : Prop :=
  ∃ c, x=some c ∧ c≤budget
def best : Option ℕ → Option ℕ → Option ℕ
  | none,y => y
  | x,none => x
  | some x,some y => some (min x y)

theorem within_best (x y : Option ℕ) (budget : ℕ) :
    Within (best x y) budget ↔ Within x budget ∨ Within y budget := by
  cases x <;> cases y <;> simp [Within,best,min_le_iff]

/-- Enumerate candidate read sets. This is the unpruned specification
of the include/skip traversal; every offered subset occurs once. -/
def scan (good : Finset Q → Prop) [DecidablePred good] (cost : Q → ℕ) :
    List (Finset Q) → Option ℕ
  | [] => none
  | R::rs => best (if good R then some (∑ q∈R,cost q) else none) (scan good cost rs)

theorem within_scan (good : Finset Q → Prop) [DecidablePred good] (cost : Q → ℕ)
    (rs : List (Finset Q)) (budget : ℕ) :
    Within (scan good cost rs) budget ↔
      ∃ R∈rs, good R ∧ (∑ q∈R,cost q)≤budget := by
  induction rs with
  | nil => simp [scan,Within]
  | cons R rs ih =>
    simp only [scan,within_best,ih,List.mem_cons]
    by_cases h : good R
    · simp only [if_pos h,Within,Option.some.injEq,exists_eq_left']
      constructor
      · rintro (hc | ⟨S,hS,hg,hc⟩)
        · exact ⟨R,Or.inl rfl,h,hc⟩
        · exact ⟨S,Or.inr hS,hg,hc⟩
      · rintro ⟨S,hS,hg,hc⟩
        rcases hS with rfl | hS
        · exact Or.inl hc
        · exact Or.inr ⟨S,hS,hg,hc⟩
    · have hn : ¬ Within none budget := by simp [Within]
      simp only [if_neg h,hn,false_or]
      constructor
      · rintro ⟨S,hS,hg,hc⟩
        exact ⟨S,Or.inr hS,hg,hc⟩
      · rintro ⟨S,hS,hg,hc⟩
        rcases hS with rfl | hS
        · exact False.elim (h hg)
        · exact ⟨S,hS,hg,hc⟩

variable [DecidableEq Q]

/-- Executable list enumeration of all subsets of the offered items. -/
def subsets : List Q → List (Finset Q)
  | [] => [∅]
  | q::qs => let ss := subsets qs; ss ++ ss.map (insert q)

theorem mem_subsets (items : List Q) (R : Finset Q) :
    R∈subsets items ↔ R⊆items.toFinset := by
  induction items generalizing R with
  | nil => simp [subsets,Finset.subset_empty]
  | cons q qs ih =>
    simp only [subsets,List.mem_append,List.mem_map,ih,List.toFinset_cons]
    constructor
    · rintro (h | ⟨S,hS,rfl⟩)
      · intro x hx
        exact Finset.mem_insert_of_mem (h hx)
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (hS hx)
    · intro h
      by_cases hq : q∈R
      · right
        refine ⟨R.erase q,?_,Finset.insert_erase hq⟩
        intro x hx
        have hx' := h (Finset.mem_of_mem_erase hx)
        exact (Finset.mem_insert.mp hx').resolve_left (Finset.ne_of_mem_erase hx)
      · left
        intro x hx
        exact (Finset.mem_insert.mp (h hx)).resolve_left (fun he => hq (he ▸ hx))

def optimize (good : Finset Q → Prop) [DecidablePred good] (cost : Q → ℕ)
    (offered : List Q) : Option ℕ := scan good cost (subsets offered)

theorem optimum (good : Finset Q → Prop) [DecidablePred good] (cost : Q → ℕ)
    (offered : List Q) (budget : ℕ) :
    Within (optimize good cost offered) budget ↔
      ∃ R : Finset Q, R⊆offered.toFinset ∧ good R ∧ (∑ q∈R,cost q)≤budget := by
  rw [optimize,within_scan]
  simp only [mem_subsets]

theorem impossible (good : Finset Q → Prop) [DecidablePred good] (cost : Q → ℕ)
    (offered : List Q) (h : optimize good cost offered=none) :
    ¬ ∃ R : Finset Q, R⊆offered.toFinset ∧ good R := by
  rintro ⟨R,hR,hg⟩
  have hh := (optimum good cost offered (∑ q∈R,cost q)).mpr ⟨R,hR,hg,le_rfl⟩
  simp [h,Within] at hh

omit [DecidableEq Q] in
theorem cost_mono (cost : Q → ℕ) {R S : Finset Q} (h : R⊆S) :
    (∑ q∈R,cost q)≤∑ q∈S,cost q :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => Nat.zero_le _)

end Search


section Integrated
variable {I T A J : Type} [Fintype I] [DecidableEq I]

noncomputable def minCertificate (alts : T → A → Prop) (rows : T → A → J → Prop)
    (w : T → A → J → I → ℝ) (l u f : I → ℝ) (cost : I → ℕ)
    (offered : List I) : Option ℕ := by
  classical
  exact optimize (fun R => Good alts rows w
    (low l f (fun i => decide (i∈R))) (high u f (fun i => decide (i∈R)))) cost offered

theorem minCertificate_spec (alts : T → A → Prop) (rows : T → A → J → Prop)
    (w : T → A → J → I → ℝ) (l u f : I → ℝ) (hf : Box l u f)
    (cost : I → ℕ) (offered : List I) (budget : ℕ) :
    Within (minCertificate alts rows w l u f cost offered) budget ↔
    ∃ R : Finset I, R⊆offered.toFinset ∧
      (∀ t, ∃ a, alts t a ∧ ∀ j, rows t a j →
        ∀ g, Box l u g → (∀ i∈R, g i=f i) → 0 < eval (w t a j) g) ∧
      (∑ q∈R,cost q)≤budget := by
  classical
  unfold minCertificate
  rw [optimum]
  constructor
  · rintro ⟨R,hR,hgood,hcost⟩
    refine ⟨R,hR,?_,hcost⟩
    have h := (finite_criterion alts rows w l u f (fun i => decide (i∈R)) hf).mp hgood
    simpa only [decide_eq_true_eq] using h
  · rintro ⟨R,hR,hgood,hcost⟩
    refine ⟨R,hR,?_,hcost⟩
    apply (finite_criterion alts rows w l u f (fun i => decide (i∈R)) hf).mpr
    simpa only [decide_eq_true_eq] using hgood
end Integrated
#print axioms mem_subsets
#print axioms minCertificate_spec

namespace Tests
def w (i : Fin 2) : ℕ := if i=0 then 4 else 7
def both (R : Finset (Fin 2)) : Prop := 0∈R ∧ 1∈R
instance (R : Finset (Fin 2)) : Decidable (both R) := inferInstanceAs (Decidable (0∈R ∧ 1∈R))
theorem cost_eleven : optimize both w [0,1] = some 11 := by decide
theorem restricted : optimize both w [0] = none := by decide
theorem cost_zero : optimize (fun _ : Finset (Fin 2) => True) w [0,1] = some 0 := by decide
end Tests

#print axioms strict_row_iff
#print axioms finite_criterion
#print axioms convex_margin
#print axioms homotopy_margin
#print axioms within_scan
#print axioms optimum
#print axioms impossible
#print axioms cost_mono
#print axioms Tests.cost_eleven
#print axioms Tests.restricted
#print axioms Tests.cost_zero
end AmbientHomotopyCertificate


namespace AmbientHomotopyCertificate
namespace PointSamples
open scoped BigOperators
set_option autoImplicit false
set_option warningAsError true

section Vertices
variable {I V : Type} [Fintype I] [Fintype V]

def Hull (P : (I → ℝ) → Prop) (v : V → I → ℝ) : Prop :=
  ∀ g, P g → ∃ t : V → ℝ, (∀ j, 0 ≤ t j) ∧ (∑ j,t j)=1 ∧
    ∀ i, g i=∑ j,t j*v j i

theorem eval_combo (w : I → ℝ) (v : V → I → ℝ) (t : V → ℝ) :
    eval w (fun i => ∑ j,t j*v j i) = eval t (fun j => eval w (v j)) := by
  unfold eval
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Exact row test when the input list really generates the feasible
polytope and its vertices are feasible. Vertex extraction is separate. -/
theorem vertex_row_iff [Nonempty V] (P : (I → ℝ) → Prop) (v : V → I → ℝ)
    (hv : ∀ j, P (v j)) (hh : Hull P v) (w : I → ℝ) :
    (∀ j, 0 < eval w (v j)) ↔ ∀ g, P g → 0 < eval w g := by
  classical
  constructor
  · intro h g hg
    obtain ⟨t,ht,hs,he⟩ := hh g hg
    obtain ⟨j,_,hm⟩ := Finset.exists_min_image (Finset.univ : Finset V)
      (fun j => eval w (v j)) Finset.univ_nonempty
    have hcomb : g = fun i => ∑ j,t j*v j i := funext he
    rw [hcomb,eval_combo]
    exact (h j).trans_le (convex_margin t (fun j => eval w (v j)) _ ht hs
      (fun j' => hm j' (Finset.mem_univ j')))
  · intro h j
    exact h _ (hv j)

theorem vertex_finite_criterion [Nonempty V] {T A J : Type}
    (alts : T → A → Prop) (rows : T → A → J → Prop)
    (w : T → A → J → I → ℝ) (P : (I → ℝ) → Prop)
    (v : V → I → ℝ) (hv : ∀ j, P (v j)) (hh : Hull P v) :
    (∀ t, ∃ a, alts t a ∧ ∀ j, rows t a j → ∀ z, 0 < eval (w t a j) (v z)) ↔
    (∀ t, ∃ a, alts t a ∧ ∀ j, rows t a j → ∀ g, P g → 0 < eval (w t a j) g) := by
  constructor
  · intro h t
    obtain ⟨a,ha,hr⟩ := h t
    exact ⟨a,ha,fun j hj => (vertex_row_iff P v hv hh _).mp (hr j hj)⟩
  · intro h t
    obtain ⟨a,ha,hr⟩ := h t
    exact ⟨a,ha,fun j hj => (vertex_row_iff P v hv hh _).mpr (hr j hj)⟩
end Vertices

section Measurement
variable {I J : Type} [Fintype J]

/-- Difference of two measurements in the same error band. -/
theorem measurement_difference (x y m e : ℝ)
    (hx : |x-m|≤e) (hy : |y-m|≤e) : |x-y|≤2*e := by
  rw [abs_le] at hx hy ⊢
  constructor <;> linarith

omit [Fintype J] in
theorem term_bound (a b e : ℝ) (h : |b|≤e) :
    |a*b| ≤ |a| * e := by
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg a)

theorem inverse_bound (B : I → J → ℝ) (d : I → ℝ) (m e : J → ℝ)
    (hinv : ∀ i, d i=∑ j,B i j*m j)
    (hm : ∀ j, |m j|≤e j) (i : I) :
    |d i| ≤ ∑ j, |B i j| * e j := by
  rw [hinv,abs_le]
  constructor
  · have h := Finset.sum_le_sum (s := (Finset.univ : Finset J))
      (fun j _ => (abs_le.mp (term_bound (B i j) (m j) (e j) (hm j))).1)
    rw [← Finset.sum_neg_distrib] at h
    exact h
  · exact Finset.sum_le_sum
      (fun j _ => (abs_le.mp (term_bound (B i j) (m j) (e j) (hm j))).2)
end Measurement

section Robust
variable {X E : Type}
def Common (near : E → X → X → Prop) (e : E) (C : Set X) (v : X) : Prop :=
  ∀ x∈C, near e v x
def Pairwise (near : E → X → X → Prop) (e : E) (C : Set X) : Prop :=
  ∀ x∈C, ∀ y∈C, near e x y

theorem robust_obstruction (near : E → X → X → Prop) (iso : X → X → Prop)
    (symm : ∀ x y, iso x y → iso y x) (trans : ∀ x y z, iso x y → iso y z → iso x z)
    (sound : ∀ e x y, near e x y → iso x y)
    (e : E) (C : Set X) (x y : X) (hx : x∈C) (hy : y∈C) (hne : ¬iso x y) :
    ¬∃ v, Common near e C v := by
  rintro ⟨v,hv⟩
  exact hne (trans x v y (symm v x (sound e v x (hv x hx))) (sound e v y (hv y hy)))

theorem common_type_iff (iso : X → X → Prop)
    (symm : ∀ x y, iso x y → iso y x) (trans : ∀ x y z, iso x y → iso y z → iso x z)
    (C : Set X) (hn : C.Nonempty) :
    (∃ v, ∀ x∈C, iso v x) ↔ ∀ x∈C, ∀ y∈C, iso x y := by
  constructor
  · rintro ⟨v,hv⟩ x hx y hy
    exact trans x v y (symm v x (hv x hx)) (hv y hy)
  · intro h
    obtain ⟨v,hv⟩ := hn
    exact ⟨v,h v hv⟩

theorem refinement_common (near : E → X → X → Prop) (e : E)
    (C D : Set X) (h : D⊆C) (v : X) :
    Common near e C v → Common near e D v := by
  intro hc x hx
  exact hc x (h hx)

theorem nested_persistence [LT E] (near : E → X → X → Prop)
    (C : E → Set X) (out : E → X)
    (nested : ∀ e' e, e'<e → C e'⊆C e) (compatible : ∀ e, out e∈C e)
    (e : E) (h : Pairwise near e (C e)) :
    ∀ e₁ e₂, e₁<e → e₂<e → near e (out e₁) (out e₂) := by
  intro e₁ e₂ h₁ h₂
  exact h _ (nested _ _ h₁ (compatible _)) _ (nested _ _ h₂ (compatible _))

theorem odd_cube_zero (x : ℝ) : x^3=0 ↔ x=0 := by
  constructor
  · intro h
    by_contra hn
    exact (pow_ne_zero 3 hn) h
  · rintro rfl
    norm_num
end Robust

namespace Tests
theorem correlated_row (a b : ℝ) (h : a=2*b+2) : 0 < a/2-b := by linarith
theorem marginal_row_fails : ¬ (0 : ℝ) < 0/2-0 := by norm_num
theorem rank_deficient : (1 : ℝ) + 1 + (-1)=1 ∧
    (1 : ℝ) + (-1) + 1=1 := by norm_num
end Tests

#print axioms vertex_row_iff
#print axioms vertex_finite_criterion
#print axioms measurement_difference
#print axioms inverse_bound
#print axioms robust_obstruction
#print axioms common_type_iff
#print axioms refinement_common
#print axioms nested_persistence
#print axioms odd_cube_zero
#print axioms Tests.correlated_row
#print axioms Tests.marginal_row_fails
#print axioms Tests.rank_deficient

section PolytopeOptimization
variable {I V Q T A J : Type} [Fintype I] [Fintype V] [Nonempty V] [DecidableEq Q]

def GoodVertices (alts : T → A → Prop) (rows : T → A → J → Prop)
    (w : T → A → J → I → ℝ) (v : V → I → ℝ) : Prop :=
  ∀ t, ∃ a, alts t a ∧ ∀ j, rows t a j → ∀ z, 0 < eval (w t a j) (v z)

/-- The fixed read selection changes the entire feasible polytope,
not independent coordinate extrema. The list may be padded by repeats. -/
noncomputable def minPolytope (alts : T → A → Prop) (rows : T → A → J → Prop)
    (w : T → A → J → I → ℝ) (v : Finset Q → V → I → ℝ)
    (cost : Q → ℕ) (offered : List Q) : Option ℕ := by
  classical
  exact optimize (fun R => GoodVertices alts rows w (v R)) cost offered

theorem minPolytope_spec (alts : T → A → Prop) (rows : T → A → J → Prop)
    (w : T → A → J → I → ℝ) (P : Finset Q → (I → ℝ) → Prop)
    (v : Finset Q → V → I → ℝ) (hv : ∀ R j, P R (v R j))
    (hh : ∀ R, Hull (P R) (v R)) (cost : Q → ℕ) (offered : List Q) (budget : ℕ) :
    Within (minPolytope alts rows w v cost offered) budget ↔
    ∃ R : Finset Q, R⊆offered.toFinset ∧
      (∀ t, ∃ a, alts t a ∧ ∀ j, rows t a j → ∀ g, P R g → 0 < eval (w t a j) g) ∧
      (∑ q∈R,cost q)≤budget := by
  classical
  unfold minPolytope
  rw [optimum]
  constructor
  · rintro ⟨R,hR,hgood,hcost⟩
    exact ⟨R,hR,(vertex_finite_criterion alts rows w (P R) (v R) (hv R) (hh R)).mp hgood,hcost⟩
  · rintro ⟨R,hR,hgood,hcost⟩
    exact ⟨R,hR,(vertex_finite_criterion alts rows w (P R) (v R) (hv R) (hh R)).mpr hgood,hcost⟩
end PolytopeOptimization

#print axioms minPolytope_spec
end PointSamples
end AmbientHomotopyCertificate
