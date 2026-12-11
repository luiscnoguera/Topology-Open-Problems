import Mathlib

namespace P1144RelativeCollars

variable {X : Type*}

-- A correction in physical coordinates does not require any uniform
-- continuity of the inverse label maps of the approximants.
theorem physical_correction [MetricSpace X] (F E : X → X) (e : ℝ)
    (h : ∀ x, dist (E x) x ≤ e) :
    ∀ x, dist (E (F x)) (F x) ≤ e := fun x => h (F x)

theorem collision_near [MetricSpace X] (f g : X → X) (a b : X)
    (r s : ℝ) (hf : dist a (f a) ≤ r) (hg : dist (g b) b ≤ s)
    (h : f a = g b) :
    dist a b ≤ r+s := by
  calc
    dist a b ≤ dist a (f a) + dist (f a) b := dist_triangle _ _ _
    _ ≤ r+s := add_le_add hf (by simpa only [h] using hg)

-- The overlap buffer contains every possible cross-branch collision.
-- Agreement just on the nominal intersection is insufficient.
theorem patched_injective {X Y : Type*} (D₁ D₂ : Set X) [DecidablePred (· ∈ D₁)]
    (f g : X → Y) (hf : Function.Injective f) (hg : Function.Injective g)
    (hcross : ∀ a ∈ D₁, ∀ b ∈ D₂, f a = g b → f b = g b) :
    Set.InjOn (fun x => if x ∈ D₁ then f x else g x) (D₁ ∪ D₂) := by
  classical
  intro a ha b hb h
  by_cases ha₁ : a ∈ D₁ <;> by_cases hb₁ : b ∈ D₁
  · simp only [if_pos ha₁, if_pos hb₁] at h
    exact hf h
  · have hb₂ := hb.resolve_left hb₁
    simp only [if_pos ha₁, if_neg hb₁] at h
    exact hf (h.trans (hcross a ha₁ b hb₂ h).symm)
  · have ha₂ := ha.resolve_left ha₁
    simp only [if_neg ha₁, if_pos hb₁] at h
    exact (hf (h.symm.trans (hcross b hb₁ a ha₂ h.symm).symm)).symm
  · simp only [if_neg ha₁, if_neg hb₁] at h
    exact hg h

-- A common branch on the overlap gives the actual restriction.
theorem patched_restrict_right {X Y : Type*} (D₁ D₂ : Set X) [DecidablePred (· ∈ D₁)]
    (f g : X → Y) (hagree : ∀ x ∈ D₁ ∩ D₂, f x = g x) :
    ∀ x ∈ D₂, (if x ∈ D₁ then f x else g x) = g x := by
  classical
  intro x hx
  by_cases h : x ∈ D₁
  · rw [if_pos h]
    exact hagree x ⟨h,hx⟩
  · exact if_neg h

-- Piece errors can only be added when a quantitative budget covers
-- the actual number of pieces.
theorem finite_budget (N : ℕ) (e ε : ℝ)
    (h : (N : ℝ)*e < ε) :
    ∀ m : ℕ, m ≤ N → 0 ≤ e → (m : ℝ)*e < ε := by
  intro m hm he
  have hm' : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hm
  exact (mul_le_mul_of_nonneg_right hm' he).trans_lt h

-- A finite partition of a continuous evolution into cells still
-- has one and only one label at every time.
theorem compose_two {X : Type*} (F G : X ≃ X) (x : X) :
    (F.trans G).symm (G (F x)) = x := by simp

#print axioms physical_correction
#print axioms collision_near
#print axioms patched_injective
#print axioms patched_restrict_right
#print axioms finite_budget
#print axioms compose_two

end P1144RelativeCollars
