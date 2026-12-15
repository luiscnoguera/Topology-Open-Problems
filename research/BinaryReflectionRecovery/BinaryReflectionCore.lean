import Mathlib

namespace BinaryReflectionRecovery

/-- Unique extension into a target implies unique extension into a retract. -/
theorem retract_extension {X R S J : Type*}
    (p : X → R) (i : S → J) (r : J → S)
    (hret : ∀ s, r (i s) = s)
    (PX : (X → J) → Prop) (PR : (R → J) → Prop)
    (QX : (X → S) → Prop) (QR : (R → S) → Prop)
    (hI : ∀ f, QX f → PX (i ∘ f))
    (hIR : ∀ f, QR f → PR (i ∘ f))
    (hR : ∀ g, PR g → QR (r ∘ g))
    (hu : ∀ f, PX f → ∃! g, PR g ∧ g ∘ p = f) :
    ∀ f, QX f → ∃! g, QR g ∧ g ∘ p = f := by
  intro f hf
  obtain ⟨g, hg, huniq⟩ := hu (i ∘ f) (hI f hf)
  have hgcomp : (r ∘ g) ∘ p = f := by
    funext x
    have h := congrFun hg.2 x
    change g (p x) = i (f x) at h
    change r (g (p x)) = f x
    rw [h, hret]
  refine ⟨r ∘ g, ⟨hR g hg.1, hgcomp⟩, ?_⟩
  intro v hv
  have hvcomp : (i ∘ v) ∘ p = i ∘ f := by
    funext x
    have h := congrFun hv.2 x
    change v (p x) = f x at h
    change i (v (p x)) = i (f x)
    rw [h]
  have he : i ∘ v = g := huniq (i ∘ v) ⟨hIR v hv.1, hvcomp⟩
  funext y
  have h := congrFun he y
  change i (v y) = g y at h
  change v y = r (g y)
  rw [← h, hret]

/-- A missing point with a lift moved by a fiber symmetry contradicts
uniqueness of both the projected lift and the lifted map. -/
theorem missing_point_obstruction {X R Y : Type*}
    (p : X → R) (pi : Y → R) (f : X → Y) (h : R → Y)
    (sym : Y → Y) (r : R)
    (hpi : pi ∘ f = p) (hh : h ∘ p = f)
    (hs : sym ∘ f = f)
    (hruniq : ∀ g : R → R, g ∘ p = p → g = id)
    (hyuniq : ∀ g : R → Y, g ∘ p = f → g = h)
    (hmoves : ∀ y, pi y = r → sym y ≠ y) : False := by
  have h1 : pi ∘ h = id := hruniq (pi ∘ h) (by
    rw [Function.comp_assoc, hh, hpi])
  have h2 : sym ∘ h = h := hyuniq (sym ∘ h) (by
    rw [Function.comp_assoc, hh, hs])
  have hp := congrFun h1 r
  have he := congrFun h2 r
  exact hmoves (h r) hp he

/-- Surjectivity and recovery of binary predicates imply recovery
of the entire profile equivalence. -/
theorem profile_kernel {X R I : Type*}
    (p : X → R) (obs : I → R → Bool)
    (sep : ∀ a b, (∀ i, obs i a = obs i b) → a = b)
    (x y : X) :
    p x = p y ↔ ∀ i, obs i (p x) = obs i (p y) := by
  constructor
  · intro h i
    rw [h]
  · exact sep _ _

/-- Equality on every profile implies a unique factor on the image. -/
theorem profile_factor {X A Y : Type*}
    (p : X → A) (f : X → Y)
    (hp : Function.Surjective p)
    (hf : ∀ x y, p x = p y → f x = f y) :
    ∃! g : A → Y, g ∘ p = f := by
  classical
  let g : A → Y := fun a => f (Classical.choose (hp a))
  have hg : g ∘ p = f := by
    funext x
    exact hf _ _ (Classical.choose_spec (hp (p x)))
  refine ⟨g, hg, ?_⟩
  intro k hk
  funext a
  obtain ⟨x, rfl⟩ := hp a
  exact (congrFun hk x).trans (congrFun hg x).symm

theorem binary_pullback_injective {X A : Type*}
    (p : X → A) (hp : Function.Surjective p)
    (U V : Set A) (h : p ⁻¹' U = p ⁻¹' V) : U = V := by
  ext a
  obtain ⟨x, rfl⟩ := hp a
  change x ∈ p ⁻¹' U ↔ x ∈ p ⁻¹' V
  rw [h]

#print axioms retract_extension
#print axioms missing_point_obstruction
#print axioms profile_kernel
#print axioms profile_factor
#print axioms binary_pullback_injective

end BinaryReflectionRecovery
