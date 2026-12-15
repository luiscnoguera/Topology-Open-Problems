import Mathlib

namespace OneObjectRecovery

theorem embedding_kernel_transfer {A B C D E F : Type*}
    (p : A → B) (q : C → D) (a : A → E) (b : C → F)
    (h : A → C) (i : B → D) (j : E → F)
    (hp : ∀ x, q (h x) = i (p x))
    (ha : ∀ x, b (h x) = j (a x))
    (hj : Function.Injective j)
    (hk : ∀ x y, q x = q y → b x = b y) :
    ∀ x y, p x = p y → a x = a y := by
  intro x y he
  apply hj
  rw [← ha x, ← ha y]
  apply hk
  rw [hp x, hp y, he]

theorem jointly_separating_kernel {A B C I : Type*} {D : I → Type*}
    (p : A → B) (a : A → C) (r : (i : I) → C → D i)
    (hsep : ∀ x y, (∀ i, r i x = r i y) → x = y)
    (h : ∀ i x y, p x = p y → r i (a x) = r i (a y)) :
    ∀ x y, p x = p y → a x = a y := by
  intro x y he
  exact hsep _ _ (fun i => h i x y he)

theorem recover_factor {A B C : Type*} (p : A → B) (a : A → C)
    (hp : Function.Surjective p)
    (h : ∀ x y, p x = p y → a x = a y) :
    ∃! b : B → C, b ∘ p = a := by
  classical
  let b : B → C := fun y => a (Classical.choose (hp y))
  have hb : b ∘ p = a := by
    funext x
    exact h _ _ (Classical.choose_spec (hp (p x)))
  refine ⟨b, hb, ?_⟩
  intro f hf
  funext y
  obtain ⟨x, rfl⟩ := hp y
  exact (congrFun hf x).trans (congrFun hb x).symm

theorem cancel_compatible {A B C D : Type*}
    (p : A → B) (b : B → C) (c : B → D) (r : C → D)
    (hp : Function.Surjective p)
    (h : ∀ x, r (b (p x)) = c (p x)) :
    ∀ y, r (b y) = c y := by
  intro y
  obtain ⟨x, rfl⟩ := hp y
  exact h x

def ConstantTuple {I X : Type*} (x : I → X) : Prop :=
  ∀ i j, x i = x j

def LabelRel {I X L : Type*} (a b : L × (I → X)) : Prop :=
  a.2 = b.2 ∧ (a.1 = b.1 ∨ ConstantTuple a.2)

theorem label_map {I X Y L : Type*} (f : X → Y)
    (a b : L × (I → X)) (h : LabelRel a b) :
    LabelRel (a.1, f ∘ a.2) (b.1, f ∘ b.2) := by
  refine ⟨congrArg (fun x => f ∘ x) h.1, ?_⟩
  rcases h.2 with hl | hc
  · exact Or.inl hl
  · exact Or.inr (fun i j => congrArg f (hc i j))

theorem label_embedding {I X Y L : Type*} (f : X → Y)
    (hf : Function.Injective f) (a b : L × (I → X))
    (h : LabelRel (a.1, f ∘ a.2) (b.1, f ∘ b.2)) :
    LabelRel a b := by
  refine ⟨funext (fun i => hf (congrFun h.1 i)), ?_⟩
  rcases h.2 with hl | hc
  · exact Or.inl hl
  · exact Or.inr (fun i j => hf (hc i j))

theorem label_regular_unique {I X L : Type*} (a b : L × (I → X))
    (h : LabelRel a b) (hn : ¬ ConstantTuple a.2) : a = b := by
  exact Prod.ext (h.2.resolve_right hn) h.1

#print axioms embedding_kernel_transfer
#print axioms jointly_separating_kernel
#print axioms recover_factor
#print axioms cancel_compatible
#print axioms label_map
#print axioms label_embedding
#print axioms label_regular_unique

end OneObjectRecovery
