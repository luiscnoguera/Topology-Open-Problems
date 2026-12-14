import Mathlib

namespace LayerAndRectangle

noncomputable def height (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem height_step (n : ℕ) :
    height n / (1 + height n) = height (n+1) := by
  unfold height
  push_cast
  have h : (0 : ℝ) ≤ n := by positivity
  field_simp

theorem layer_step (n : ℕ) (l : ℝ) :
    (l * height n) / (1 + height n) = l * height (n+1) := by
  rw [← height_step n]
  ring

theorem recover_core {X : Type*} (T : X → X) (hT : Function.Injective T)
    (x : X) (hx : ∀ n : ℕ, x ∈ Set.range (T^[n+1])) :
    ∃ y, T y = x ∧ ∀ n : ℕ, y ∈ Set.range (T^[n]) := by
  obtain ⟨y, hy⟩ := hx 0
  have hTy : T y = x := by simpa using hy
  refine ⟨y, hTy, ?_⟩
  intro n
  obtain ⟨z, hz⟩ := hx n
  refine ⟨z, hT ?_⟩
  rw [hTy, ← hz, Function.iterate_succ_apply']

/-- A finite rectangular witness covering all tuples of marked points can
    be enlarged to a single coordinate carrier using membership profiles. -/
theorem profile_recovery {X I J : Type*}
    (B : J → I → Set X) (U : Set (I → X)) (F : Set X)
    (hsub : ∀ j, {f | ∀ i, f i ∈ B j i} ⊆ U)
    (hcover : ∀ f : I → X, (∀ i, f i ∈ F) → ∃ j, ∀ i, f i ∈ B j i) :
    ∃ V : Set X, F ⊆ V ∧ {f | ∀ i, f i ∈ V} ⊆ U := by
  classical
  let V : Set X := {y | ∃ x ∈ F, ∀ j i, x ∈ B j i → y ∈ B j i}
  refine ⟨V, ?_, ?_⟩
  · intro x hx
    exact ⟨x, hx, fun _ _ h => h⟩
  · intro f hf
    have h : ∀ i, ∃ x ∈ F, ∀ j k, x ∈ B j k → f i ∈ B j k := hf
    choose g hgF hg using h
    obtain ⟨j, hj⟩ := hcover g hgF
    exact hsub j (fun i => hg i j i (hj i))

end LayerAndRectangle
#print axioms LayerAndRectangle.height_step
#print axioms LayerAndRectangle.layer_step
#print axioms LayerAndRectangle.recover_core
#print axioms LayerAndRectangle.profile_recovery
