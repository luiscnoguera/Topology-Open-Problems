import Mathlib
open Set Topology

theorem sectionInjective {A B : Type*} (f : B → A) (s : A → B)
    (h : ∀ x, f (s x) = x) : Function.Injective s := by
  intro x y he
  calc
    x = f (s x) := (h x).symm
    _ = f (s y) := congrArg f he
    _ = y := h y

theorem sectionImage {A B : Type*} (f : B → A) (s : A → B)
    (h : ∀ x, f (s x) = x) : f '' (Set.range s) = Set.univ := by
  ext x
  constructor
  · intro _; trivial
  · intro _
    exact ⟨s x, ⟨x, rfl⟩, h x⟩

theorem arcComponentOnto {A B : Type*} (f : B → A)
    (C : Set B) (J : Set A) (hsub : C ⊆ f ⁻¹' J)
    (lift : ∀ x ∈ J, ∃ y ∈ C, f y = x) : f '' C = J := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hsub hy
  · intro hx
    rcases lift x hx with ⟨y, hy, he⟩
    exact ⟨y, hy, he⟩

theorem liftClassRestriction {F : Type*} (O M : Set F)
    (hOM : O ⊆ M) (P : F → Prop)
    (hM : ∀ f ∈ M, P f) : ∀ f ∈ O, P f :=
  fun f hf => hM f (hOM hf)

#print axioms sectionInjective
#print axioms sectionImage
#print axioms arcComponentOnto
#print axioms liftClassRestriction

theorem puncturedImage {A B : Type*} (f : A → B) (S : Set A) (s : A)
    (h : ∀ x ∈ S, f x = f s → x = s) :
    f '' (S \ {s}) = (f '' S) \ {f s} := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨⟨x, hx.1, rfl⟩, ?_⟩
    intro he
    exact hx.2 (Set.mem_singleton_iff.mpr (h x hx.1 (Set.mem_singleton_iff.mp he)))
  · rintro ⟨⟨x, hx, rfl⟩, hne⟩
    refine ⟨x, ⟨hx, ?_⟩, rfl⟩
    intro he
    have e : x = s := Set.mem_singleton_iff.mp he
    exact hne (by rw [e]; simp)

#print axioms puncturedImage
