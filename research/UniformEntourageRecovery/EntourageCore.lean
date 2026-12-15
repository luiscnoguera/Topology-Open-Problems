import Mathlib

namespace UniformEntourageRecovery
open Set

variable {G : Type*} [Group G]

def invariant (W : Set G) : Prop :=
  ∀ g w : G, w ∈ W → g * w * g⁻¹ ∈ W

def leftTranslate (g : G) (W : Set G) : Set G :=
  (fun w => g * w) '' W

def rightTranslate (W : Set G) (g : G) : Set G :=
  (fun w => w * g) '' W

theorem translate_eq (W : Set G) (hW : invariant W) (g : G) :
    leftTranslate g W = rightTranslate W g := by
  ext x
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine ⟨g * w * g⁻¹, hW g w hw, ?_⟩
    group
  · rintro ⟨w, hw, rfl⟩
    refine ⟨g⁻¹ * w * (g⁻¹)⁻¹, hW g⁻¹ w hw, ?_⟩
    group

theorem cover_transport (W A F : Set G) (hW : invariant W)
    (h : A ⊆ ⋃ g ∈ F, leftTranslate g W) :
    A ⊆ ⋃ g ∈ F, rightTranslate W g := by
  intro x hx
  obtain ⟨g, hg⟩ := mem_iUnion.mp (h hx)
  obtain ⟨hf, hmem⟩ := mem_iUnion.mp hg
  exact mem_iUnion.mpr ⟨g, mem_iUnion.mpr ⟨hf, translate_eq W hW g ▸ hmem⟩⟩

theorem discrete_transport (W A : Set G) (hW : invariant W)
    (h : ∀ a ∈ A, ∀ b ∈ A, a ≠ b →
      Disjoint (leftTranslate a W) (leftTranslate b W)) :
    ∀ a ∈ A, ∀ b ∈ A, a ≠ b →
      Disjoint (rightTranslate W a) (rightTranslate W b) := by
  intro a ha b hb hab
  rw [← translate_eq W hW a, ← translate_eq W hW b]
  exact h a ha b hb hab

theorem product_estimate (d : G → G → ℝ)
    (tri : ∀ x y z, d x z ≤ d x y + d y z)
    (left : ∀ g x y, d (g * x) (g * y) = d x y)
    (right : ∀ g x y, d (x * g) (y * g) = d x y)
    (a b c e : G) : d (a * b) (c * e) ≤ d a c + d b e := by
  calc
    d (a * b) (c * e) ≤ d (a * b) (c * b) + d (c * b) (c * e) := tri _ _ _
    _ = d a c + d b e := by rw [right, left]

#print axioms translate_eq
#print axioms cover_transport
#print axioms discrete_transport
#print axioms product_estimate
end UniformEntourageRecovery
