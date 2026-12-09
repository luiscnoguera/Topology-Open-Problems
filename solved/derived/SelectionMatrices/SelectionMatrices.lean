import Mathlib

/-! Selection principles as matrices of observations. Indexed formulations
are explicit; no equivalence with a set-of-sets convention is assumed. -/
namespace SelectionMatrices
open Set
set_option autoImplicit false
set_option warningAsError true
universe u
variable {X : Type u}

abbrev CoverMatrix (X : Type u) := ℕ → ℕ → Set X
abbrev FunctionMatrix (X : Type u) := ℕ → ℕ → X → ℝ

def RowGamma (U : CoverMatrix X) : Prop :=
  ∀ n x, ∃ M : ℕ, ∀ m ≥ M, x ∈ U n m

def OmegaTail (U : CoverMatrix X) (g : ℕ → ℕ) : Prop :=
  ∀ F : Finset X, ∀ N : ℕ, ∃ n ≥ N, ∀ x ∈ F, x ∈ U n (g n)

def GammaTail (U : CoverMatrix X) (g : ℕ → ℕ) : Prop :=
  ∀ x : X, ∃ N : ℕ, ∀ n ≥ N, x ∈ U n (g n)

def RowNull (f : FunctionMatrix X) : Prop :=
  ∀ n x, ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ m ≥ M, |f n m x| < ε

def SmallTail (f : FunctionMatrix X) (g : ℕ → ℕ) : Prop :=
  ∀ F : Finset X, ∀ ε : ℝ, 0 < ε → ∀ N : ℕ,
    ∃ n ≥ N, ∀ x ∈ F, |f n (g n) x| < ε

def NullTail (f : FunctionMatrix X) (g : ℕ → ℕ) : Prop :=
  ∀ x : X, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, |f n (g n) x| < ε

noncomputable def indicatorBad (U : CoverMatrix X) : FunctionMatrix X :=
  by
    classical
    exact fun n m x => if x ∈ U n m then 0 else 1

theorem indicator_row_iff (U : CoverMatrix X) :
    RowNull (indicatorBad U) ↔ RowGamma U := by
  classical
  constructor
  · intro h n x
    obtain ⟨M,hM⟩ := h n x 1 zero_lt_one
    refine ⟨M,?_⟩
    intro m hm
    by_contra hx
    have hh := hM m hm
    simp [indicatorBad,hx] at hh
  · intro h n x ε hε
    obtain ⟨M,hM⟩ := h n x
    exact ⟨M,fun m hm => by simpa [indicatorBad,hM m hm] using hε⟩

theorem indicator_omega_iff (U : CoverMatrix X) (g : ℕ → ℕ) :
    SmallTail (indicatorBad U) g ↔ OmegaTail U g := by
  classical
  constructor
  · intro h F N
    obtain ⟨n,hn,hh⟩ := h F 1 zero_lt_one N
    refine ⟨n,hn,?_⟩
    intro x hx
    by_contra hnx
    have hbad := hh x hx
    simp [indicatorBad,hnx] at hbad
  · intro h F ε hε N
    obtain ⟨n,hn,hh⟩ := h F N
    exact ⟨n,hn,fun x hx => by simpa [indicatorBad,hh x hx] using hε⟩

theorem indicator_gamma_iff (U : CoverMatrix X) (g : ℕ → ℕ) :
    NullTail (indicatorBad U) g ↔ GammaTail U g := by
  classical
  constructor
  · intro h x
    obtain ⟨N,hN⟩ := h x 1 zero_lt_one
    refine ⟨N,?_⟩
    intro n hn
    by_contra hx
    have hh := hN n hn
    simp [indicatorBad,hx] at hh
  · intro h x ε hε
    obtain ⟨N,hN⟩ := h x
    exact ⟨N,fun n hn => by simpa [indicatorBad,hN n hn] using hε⟩

def threshold (f : FunctionMatrix X) : CoverMatrix X :=
  fun n m => {x | |f n m x| < 1 / ((n : ℝ)+1)}

theorem threshold_row (f : FunctionMatrix X) (hf : RowNull f) :
    RowGamma (threshold f) := by
  intro n x
  exact hf n x _ (by positivity)

theorem threshold_small (f : FunctionMatrix X) (g : ℕ → ℕ)
    (h : OmegaTail (threshold f) g) : SmallTail f g := by
  intro F ε hε N
  obtain ⟨M,hM⟩ := exists_nat_gt (1 / ε)
  have hm (n : ℕ) (hn : M ≤ n) : 1 / ((n : ℝ)+1) < ε := by
    have hle : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hmul := (div_lt_iff₀ hε).mp hM
    apply (div_lt_iff₀ (by positivity : 0 < (n : ℝ)+1)).mpr
    nlinarith [mul_nonneg hε.le (sub_nonneg.mpr hle)]
  obtain ⟨n,hn,hh⟩ := h F (max M N)
  exact ⟨n,(le_max_right _ _).trans hn,fun x hx =>
    (hh x hx).trans (hm n ((le_max_left _ _).trans hn))⟩

theorem threshold_null (f : FunctionMatrix X) (g : ℕ → ℕ)
    (h : GammaTail (threshold f) g) : NullTail f g := by
  intro x ε hε
  obtain ⟨M,hM⟩ := exists_nat_gt (1 / ε)
  obtain ⟨N,hN⟩ := h x
  refine ⟨max M N,?_⟩
  intro n hn
  have hle : (M : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (le_max_left M N).trans hn
  have hmul := (div_lt_iff₀ hε).mp hM
  have hh : 1 / ((n : ℝ)+1) < ε := by
    apply (div_lt_iff₀ (by positivity : 0 < (n : ℝ)+1)).mpr
    nlinarith [mul_nonneg hε.le (sub_nonneg.mpr hle)]
  exact (hN n ((le_max_right _ _).trans hn)).trans hh

section Topology
variable [TopologicalSpace X]

def OpenOmegaSelect (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ U : CoverMatrix X, (∀ n m, IsOpen (U n m)) → RowGamma U →
    ∃ g, OmegaTail U g

def OpenGammaSelect (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ U : CoverMatrix X, (∀ n m, IsOpen (U n m)) → RowGamma U →
    ∃ g, GammaTail U g

def ClopenOmegaSelect (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ U : CoverMatrix X, (∀ n m, IsClopen (U n m)) → RowGamma U →
    ∃ g, OmegaTail U g

def ClopenGammaSelect (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ U : CoverMatrix X, (∀ n m, IsClopen (U n m)) → RowGamma U →
    ∃ g, GammaTail U g

def OpenSublevels (f : FunctionMatrix X) : Prop :=
  ∀ n m (ε : ℝ), IsOpen {x | |f n m x| < ε}

theorem indicator_sublevels (U : CoverMatrix X) (ho : ∀ n m, IsOpen (U n m)) :
    OpenSublevels (indicatorBad U) := by
  classical
  intro n m ε
  by_cases h0 : ε ≤ 0
  · have he : {x | |indicatorBad U n m x| < ε} = ∅ := by
      ext x
      simp only [mem_setOf_eq,mem_empty_iff_false,iff_false]
      exact fun h => (not_lt_of_ge (h0.trans (abs_nonneg _))) h
    rw [he]
    exact isOpen_empty
  · by_cases h1 : 1 < ε
    · have he : {x | |indicatorBad U n m x| < ε} = univ := by
        ext x
        by_cases hx : x ∈ U n m
        · simp [indicatorBad,hx,lt_of_not_ge h0]
        · simp [indicatorBad,hx,h1]
      rw [he]
      exact isOpen_univ
    · have he : {x | |indicatorBad U n m x| < ε} = U n m := by
        ext x
        by_cases hx : x ∈ U n m
        · simp [indicatorBad,hx,lt_of_not_ge h0]
        · simp [indicatorBad,hx,h1]
      rw [he]
      exact ho n m

theorem open_omega_function_iff :
    OpenOmegaSelect X ↔
      ∀ f : FunctionMatrix X, OpenSublevels f → RowNull f → ∃ g, SmallTail f g := by
  constructor
  · intro h f ho hf
    obtain ⟨g,hg⟩ := h (threshold f) (fun n m => ho n m _) (threshold_row f hf)
    exact ⟨g,threshold_small f g hg⟩
  · intro h U ho hU
    obtain ⟨g,hg⟩ := h (indicatorBad U) (indicator_sublevels U ho)
      ((indicator_row_iff U).mpr hU)
    exact ⟨g,(indicator_omega_iff U g).mp hg⟩

theorem open_gamma_function_iff :
    OpenGammaSelect X ↔
      ∀ f : FunctionMatrix X, OpenSublevels f → RowNull f → ∃ g, NullTail f g := by
  constructor
  · intro h f ho hf
    obtain ⟨g,hg⟩ := h (threshold f) (fun n m => ho n m _) (threshold_row f hf)
    exact ⟨g,threshold_null f g hg⟩
  · intro h U ho hU
    obtain ⟨g,hg⟩ := h (indicatorBad U) (indicator_sublevels U ho)
      ((indicator_row_iff U).mpr hU)
    exact ⟨g,(indicator_gamma_iff U g).mp hg⟩

/-- An explicit sufficient condition for transfer from clopen to open
selection; it is an additional hypothesis, not automatic in a clopen basis. -/
def GammaRefinement (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ U : CoverMatrix X, (∀ n m, IsOpen (U n m)) → RowGamma U →
    ∃ V : CoverMatrix X, (∀ n m, IsClopen (V n m)) ∧ RowGamma V ∧
      ∀ n m, V n m ⊆ U n m

theorem omega_refinement_transfer (hr : GammaRefinement X)
    (hc : ClopenOmegaSelect X) : OpenOmegaSelect X := by
  intro U ho hU
  obtain ⟨V,hV,hrow,hsub⟩ := hr U ho hU
  obtain ⟨g,hg⟩ := hc V hV hrow
  refine ⟨g,?_⟩
  intro F N
  obtain ⟨n,hn,hh⟩ := hg F N
  exact ⟨n,hn,fun x hx => hsub n (g n) (hh x hx)⟩

theorem gamma_refinement_transfer (hr : GammaRefinement X)
    (hc : ClopenGammaSelect X) : OpenGammaSelect X := by
  intro U ho hU
  obtain ⟨V,hV,hrow,hsub⟩ := hr U ho hU
  obtain ⟨g,hg⟩ := hc V hV hrow
  refine ⟨g,?_⟩
  intro x
  obtain ⟨N,hN⟩ := hg x
  exact ⟨N,fun n hn => hsub n (g n) (hN n hn)⟩

/-- A dense-tail sequence of omitted points prevents closed shrinkings.
The last hypothesis is the closed-set formulation of the Baire property. -/
theorem dense_tail_no_closed_shrinking (a : ℕ → X)
    (hd : ∀ N : ℕ, ∀ O : Set X, IsOpen O → O.Nonempty →
      ∃ n ≥ N, a n ∈ O)
    (hb : ∀ C : ℕ → Set X, (∀ n, IsClosed (C n)) →
      (∀ x : X, ∃ n, x ∈ C n) → ∃ n, (interior (C n)).Nonempty) :
    ¬ ∃ V : ℕ → Set X, (∀ n, IsClosed (V n)) ∧
      (∀ n, a n ∉ V n) ∧ (∀ x : X, ∃ N : ℕ, ∀ n ≥ N, x ∈ V n) := by
  rintro ⟨V,hV,ha,hcov⟩
  let C : ℕ → Set X := fun N => ⋂ n : {n : ℕ // N ≤ n}, V n.val
  have hc : ∀ N, IsClosed (C N) := fun N => isClosed_iInter (fun n => hV n.val)
  have hu : ∀ x : X, ∃ N, x ∈ C N := by
    intro x
    obtain ⟨N,hN⟩ := hcov x
    exact ⟨N,mem_iInter.mpr (fun n => hN n.val n.property)⟩
  obtain ⟨N,hN⟩ := hb C hc hu
  obtain ⟨n,hn,hmem⟩ := hd N (interior (C N)) isOpen_interior hN
  have hh : a n ∈ C N := interior_subset hmem
  exact ha n (mem_iInter.mp hh ⟨n,hn⟩)


/-- Strong zero-dimensional separation, stated as an explicit hypothesis. -/
def ClopenSandwich (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ A B : Set X, IsClosed A → IsOpen B → A ⊆ B →
    ∃ V : Set X, IsClopen V ∧ A ⊆ V ∧ V ⊆ B

theorem indicator_continuous (U : CoverMatrix X)
    (hc : ∀ n m, IsClopen (U n m)) (n m : ℕ) :
    Continuous (indicatorBad U n m) := by
  classical
  apply continuous_def.mpr
  intro O hO
  by_cases h0 : (0 : ℝ) ∈ O <;> by_cases h1 : (1 : ℝ) ∈ O
  · have he : (indicatorBad U n m) ⁻¹' O = univ := by
      ext x
      by_cases hx : x ∈ U n m <;> simp [indicatorBad,hx,h0,h1]
    rw [he]
    exact isOpen_univ
  · have he : (indicatorBad U n m) ⁻¹' O = U n m := by
      ext x
      by_cases hx : x ∈ U n m <;> simp [indicatorBad,hx,h0,h1]
    rw [he]
    exact (hc n m).2
  · have he : (indicatorBad U n m) ⁻¹' O = (U n m)ᶜ := by
      ext x
      by_cases hx : x ∈ U n m <;> simp [indicatorBad,hx,h0,h1]
    rw [he]
    exact (hc n m).1.isOpen_compl
  · have he : (indicatorBad U n m) ⁻¹' O = ∅ := by
      ext x
      by_cases hx : x ∈ U n m <;> simp [indicatorBad,hx,h0,h1]
    rw [he]
    exact isOpen_empty

theorem continuous_clopen_threshold (hs : ClopenSandwich X) (f : FunctionMatrix X)
    (hf : ∀ n m, Continuous (f n m)) (hn : RowNull f) :
    ∃ V : CoverMatrix X, (∀ n m, IsClopen (V n m)) ∧ RowGamma V ∧
      ∀ n m, V n m ⊆ threshold f n m := by
  classical
  have hw (n m : ℕ) : ∃ V : Set X, IsClopen V ∧
      {x | |f n m x| ≤ 1 / (2*((n : ℝ)+1))} ⊆ V ∧ V ⊆ threshold f n m := by
    have hp : 0 < ((n : ℝ)+1) := by positivity
    have hlt : 1 / (2*((n : ℝ)+1)) < 1 / ((n : ℝ)+1) := by
      apply (div_lt_div_iff₀ (by positivity) hp).mpr
      linarith
    apply hs _ _
    · exact isClosed_le (hf n m).abs continuous_const
    · exact isOpen_lt (hf n m).abs continuous_const
    · intro x hx
      exact (show |f n m x| ≤ 1 / (2*((n : ℝ)+1)) from hx).trans_lt hlt
  choose V hV hsub hth using hw
  refine ⟨V,hV,?_,hth⟩
  intro n x
  obtain ⟨M,hM⟩ := hn n x (1 / (2*((n : ℝ)+1))) (by positivity)
  exact ⟨M,fun m hm => hsub n m (hM m hm).le⟩

theorem clopen_omega_continuous_iff (hs : ClopenSandwich X) :
    ClopenOmegaSelect X ↔
      ∀ f : FunctionMatrix X, (∀ n m, Continuous (f n m)) →
        RowNull f → ∃ g, SmallTail f g := by
  constructor
  · intro h f hf hn
    obtain ⟨V,hV,hrow,hsub⟩ := continuous_clopen_threshold hs f hf hn
    obtain ⟨g,hg⟩ := h V hV hrow
    refine ⟨g,threshold_small f g ?_⟩
    intro F N
    obtain ⟨n,hn',hh⟩ := hg F N
    exact ⟨n,hn',fun x hx => hsub n (g n) (hh x hx)⟩
  · intro h U hU hr
    obtain ⟨g,hg⟩ := h (indicatorBad U) (indicator_continuous U hU)
      ((indicator_row_iff U).mpr hr)
    exact ⟨g,(indicator_omega_iff U g).mp hg⟩

theorem clopen_gamma_continuous_iff (hs : ClopenSandwich X) :
    ClopenGammaSelect X ↔
      ∀ f : FunctionMatrix X, (∀ n m, Continuous (f n m)) →
        RowNull f → ∃ g, NullTail f g := by
  constructor
  · intro h f hf hn
    obtain ⟨V,hV,hrow,hsub⟩ := continuous_clopen_threshold hs f hf hn
    obtain ⟨g,hg⟩ := h V hV hrow
    refine ⟨g,threshold_null f g ?_⟩
    intro x
    obtain ⟨N,hN⟩ := hg x
    exact ⟨N,fun n hn' => hsub n (g n) (hN n hn')⟩
  · intro h U hU hr
    obtain ⟨g,hg⟩ := h (indicatorBad U) (indicator_continuous U hU)
      ((indicator_row_iff U).mpr hr)
    exact ⟨g,(indicator_gamma_iff U g).mp hg⟩

end Topology
#print axioms clopen_omega_continuous_iff
#print axioms clopen_gamma_continuous_iff
#print axioms indicator_omega_iff
#print axioms indicator_gamma_iff
#print axioms threshold_small
#print axioms threshold_null
#print axioms open_omega_function_iff
#print axioms open_gamma_function_iff
#print axioms omega_refinement_transfer
#print axioms gamma_refinement_transfer
#print axioms dense_tail_no_closed_shrinking
end SelectionMatrices
