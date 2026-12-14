import Mathlib

open Set Filter Topology
namespace DyadicSensitivity

variable {I : Type*}

def agrees (F : Finset I) (x y : I → Bool) : Prop :=
  ∀ i ∈ F, x i = y i

def project (F : Finset I) [DecidableEq I] (x : I → Bool) : I → Bool :=
  fun i => if i ∈ F then x i else false

def sensitive (g : (I → Bool) → ℝ) (δ : ℝ) (i : I) : Prop :=
  ∃ x y, (∀ j, j ≠ i → x j = y j) ∧ δ < |g x - g y|

/-- A finite uniform observation support contains every sufficiently
sensitive coordinate. -/
theorem sensitive_subset (g : (I → Bool) → ℝ) (δ : ℝ) (F : Finset I)
    (h : ∀ x y, agrees F x y → |g x - g y| < δ) :
    {i | sensitive g δ i} ⊆ (F : Set I) := by
  classical
  intro i hi
  by_contra hn
  obtain ⟨x, y, hxy, hδ⟩ := hi
  have hag : agrees F x y := by
    intro j hj
    apply hxy j
    intro he
    subst j
    exact hn hj
  exact (not_lt_of_ge (le_of_lt (h x y hag))) hδ

theorem finite_sensitive (g : (I → Bool) → ℝ) (δ : ℝ) (F : Finset I)
    (h : ∀ x y, agrees F x y → |g x - g y| < δ) :
    {i | sensitive g δ i}.Finite :=
  F.finite_toSet.subset (sensitive_subset g δ F h)

/-- Projection retains every finite equality observation, even when
the projection support is unrelated to the observation support. -/
theorem project_preserves_agreement [DecidableEq I] (F J : Finset I)
    (x y : I → Bool) (h : agrees J x y) :
    agrees J (project F x) (project F y) := by
  intro i hi
  unfold project
  split
  · exact h i hi
  · rfl

theorem project_agrees [DecidableEq I] (F : Finset I) (x : I → Bool) :
    agrees F x (project F x) := by
  intro i hi
  simp [project, hi]

/-- The finite projection samples only finitely many actual cube points. -/
theorem finite_project_range [DecidableEq I] (F : Finset I) :
    (Set.range (project F)).Finite := by
  let e : (F → Bool) → I → Bool :=
    fun c i => if hi : i ∈ F then c ⟨i, hi⟩ else false
  apply (Set.finite_range e).subset
  rintro _ ⟨x, rfl⟩
  refine ⟨fun i => x i, ?_⟩
  funext i
  by_cases hi : i ∈ F <;> simp [e, project, hi]

/-- Every sensitive-support stratum is point-finite when its support
code is injective and all observed supports lie in a fixed finite set. -/
theorem finite_stratum {G : Type*} (code : G → Finset I)
    (hinj : Function.Injective code) (A : Set G) (F : Finset I)
    (h : ∀ g ∈ A, code g ⊆ F) : A.Finite := by
  classical
  let enc : A → ↥F.powerset :=
    fun g => ⟨code g.1, Finset.mem_powerset.mpr (h g.1 g.2)⟩
  have he : Function.Injective enc := by
    intro g k hg
    apply Subtype.ext
    exact hinj (congrArg Subtype.val hg)
  letI : Finite A := Finite.of_injective enc he
  exact Set.toFinite A

/-- The finite projection estimate yields the recovered modulus at
every observation support of f, with no dependence on the support F
chosen by the center g. -/
theorem projected_oscillation [DecidableEq I]
    (f g : (I → Bool) → ℝ) (F J : Finset I) (ε δ : ℝ)
    (happrox : ∀ x, |g x - g (project F x)| ≤ ε)
    (htest : ∀ x, |g (project F x) - f (project F x)| ≤ ε)
    (hf : ∀ x y, agrees J x y → |f x - f y| ≤ δ)
    (x y : I → Bool) (hxy : agrees J x y) :
    |g x - g y| ≤ δ + 4 * ε := by
  have h1 := abs_le.mp (happrox x)
  have h2 := abs_le.mp (htest x)
  have h3 := abs_le.mp (hf _ _ (project_preserves_agreement F J x y hxy))
  have h4 := abs_le.mp (htest y)
  have h5 := abs_le.mp (happrox y)
  apply abs_le.mpr
  constructor <;> linarith [h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,h4.1,h4.2,h5.1,h5.2]

#print axioms sensitive_subset
#print axioms finite_sensitive
#print axioms project_preserves_agreement
#print axioms finite_project_range
#print axioms finite_stratum
#print axioms projected_oscillation
end DyadicSensitivity
