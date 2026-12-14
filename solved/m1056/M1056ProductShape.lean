import Mathlib

open scoped ContinuousMap

namespace ProductShape

abbrev Limit (X : ℕ → Type*) (f : ∀ n, X (n+1) → X n) :=
  {x : ∀ n, X n // ∀ n, f n (x (n+1)) = x n}

def pairBond {X Y : ℕ → Type*}
    (f : ∀ n, X (n+1) → X n) (g : ∀ n, Y (n+1) → Y n)
    (n : ℕ) (p : X (n+1) × Y (n+1)) : X n × Y n :=
  (f n p.1, g n p.2)

def pack {X Y : ℕ → Type*}
    (f : ∀ n, X (n+1) → X n) (g : ∀ n, Y (n+1) → Y n)
    (p : Limit X f × Limit Y g) :
    Limit (fun n => X n × Y n) (pairBond f g) :=
  ⟨fun n => (p.1.val n,p.2.val n),
    fun n => Prod.ext (p.1.property n) (p.2.property n)⟩

def unpack {X Y : ℕ → Type*}
    (f : ∀ n, X (n+1) → X n) (g : ∀ n, Y (n+1) → Y n)
    (p : Limit (fun n => X n × Y n) (pairBond f g)) :
    Limit X f × Limit Y g :=
  (⟨fun n => (p.val n).1,fun n => congrArg Prod.fst (p.property n)⟩,
   ⟨fun n => (p.val n).2,fun n => congrArg Prod.snd (p.property n)⟩)

def limitProductHomeo {X Y : ℕ → Type*}
    [∀ n, TopologicalSpace (X n)] [∀ n, TopologicalSpace (Y n)]
    (f : ∀ n, X (n+1) → X n) (g : ∀ n, Y (n+1) → Y n) :
    (Limit X f × Limit Y g) ≃ₜ Limit (fun n => X n × Y n) (pairBond f g) where
  toFun := pack f g
  invFun := unpack f g
  left_inv := by
    intro p
    apply Prod.ext <;> apply Subtype.ext <;> rfl
  right_inv := by
    intro p
    apply Subtype.ext
    funext n
    exact Prod.eta _
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro n
    exact ((continuous_apply n).comp (continuous_subtype_val.comp continuous_fst)).prodMk
      ((continuous_apply n).comp (continuous_subtype_val.comp continuous_snd))
  continuous_invFun := by
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      apply continuous_pi
      intro n
      exact continuous_fst.comp ((continuous_apply n).comp continuous_subtype_val)
    · apply Continuous.subtype_mk
      apply continuous_pi
      intro n
      exact continuous_snd.comp ((continuous_apply n).comp continuous_subtype_val)

def productStageEquiv {A B C D : Type*}
    [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] [TopologicalSpace D]
    (h : A ≃ₕ B) (k : C ≃ₕ D) :
    (A × C) ≃ₕ (B × D) :=
  h.prodCongr k

theorem orbit_product_closure {G H X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    (f : G → X) (g : H → Y) :
    closure (Set.range (fun p : G × H => (f p.1,g p.2))) =
      closure (Set.range f) ×ˢ closure (Set.range g) := by
  have he : Set.range (fun p : G × H => (f p.1,g p.2)) =
      Set.range f ×ˢ Set.range g := by
    ext p
    constructor
    · rintro ⟨⟨a,b⟩,rfl⟩
      exact ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩
    · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
      exact ⟨(a,b),Prod.ext ha hb⟩
  rw [he,closure_prod_eq]

end ProductShape

#print axioms ProductShape.limitProductHomeo
#print axioms ProductShape.productStageEquiv
#print axioms ProductShape.orbit_product_closure
