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
    · simp only [if_neg h,Within,Option.noConfusion,false_and,exists_false, false_or]
      constructor
      · rintro ⟨S,hS,hg,hc⟩
        exact ⟨S,Or.inr hS,hg,hc⟩
      · rintro ⟨S,hS,hg,hc⟩
        rcases hS with rfl | hS
        · exact False.elim (h hg)
        · exact ⟨S,hS,hg,hc⟩

variable [DecidableEq Q]

def optimize (good : Finset Q → Prop) [DecidablePred good] (cost : Q → ℕ)
    (offered : Finset Q) : Option ℕ := scan good cost offered.powerset.toList

theorem optimum (good : Finset Q → Prop) [DecidablePred good] (cost : Q → ℕ)
    (offered : Finset Q) (budget : ℕ) :
    Within (optimize good cost offered) budget ↔
      ∃ R : Finset Q, R⊆offered ∧ good R ∧ (∑ q∈R,cost q)≤budget := by
  rw [optimize,within_scan]
  simp only [Finset.mem_toList,Finset.mem_powerset]

theorem impossible (good : Finset Q → Prop) [DecidablePred good] (cost : Q → ℕ)
    (offered : Finset Q) (h : optimize good cost offered=none) :
    ¬ ∃ R : Finset Q, R⊆offered ∧ good R := by
  rintro ⟨R,hR,hg⟩
  have hh := (optimum good cost offered (∑ q∈R,cost q)).mpr ⟨R,hR,hg,le_rfl⟩
  simpa [h,Within] using hh

/-- Both pruning rules are justified by nonnegative additive costs:
a superset cannot improve the cost of a valid partial selection, nor
beat an incumbent already no larger than the partial cost. -/
theorem cost_mono (cost : Q → ℕ) {R S : Finset Q} (h : R⊆S) :
    (∑ q∈R,cost q)≤∑ q∈S,cost q :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => Nat.zero_le _)

end Search

namespace Tests
def w (i : Fin 2) : ℕ := if i=0 then 4 else 7
def both (R : Finset (Fin 2)) : Prop := 0∈R ∧ 1∈R
instance (R : Finset (Fin 2)) : Decidable (both R) := inferInstanceAs (Decidable (0∈R ∧ 1∈R))
theorem cost_eleven : optimize both w {0,1} = some 11 := by decide
theorem restricted : optimize both w {0} = none := by decide
theorem cost_zero : optimize (fun _ : Finset (Fin 2) => True) w {0,1} = some 0 := by decide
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
