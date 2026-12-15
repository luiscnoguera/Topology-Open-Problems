import Mathlib

open Set Filter

namespace ProximityRigidity

theorem distinct_contact_impossible {X : Type*}
    (R S : X → X → Prop) (A B : Set X) (t : X)
    (hdisj : Disjoint A B)
    (hin : ∀ a ∈ A, S a t)
    (hout : ∀ b ∈ B, S t b)
    (hsep : ∀ a b, R a b → S a t → S t b → a = b)
    (hprox : ∃ a ∈ A, ∃ b ∈ B, R a b) : False := by
  obtain ⟨a, ha, b, hb, hr⟩ := hprox
  have he := hsep a b hr (hin a ha) (hout b hb)
  subst b
  exact Set.disjoint_left.mp hdisj ha hb

theorem shared_contact {X : Type*} (F : Filter X) [NeBot F]
    (S T : X → X → Prop) (t u : X)
    (h1 : ∀ᶠ z in F, S t z)
    (h2 : ∀ᶠ z in F, S z u)
    (hcomp : ∀ x y z, S x y → S y z → T x z) : T t u := by
  have hh : ∀ᶠ z in F, T t u := by
    filter_upwards [h1, h2] with z hz hz'
    exact hcomp t z u hz hz'
  obtain ⟨_, h⟩ := hh.exists
  exact h

def Extend {Y Z : Type*} (P : Y → Y → Prop) (D E : Set Y)
    (L : Z → Z → Prop) : Sum Y Z → Sum Y Z → Prop
  | .inl x, .inl y => P x y
  | .inl x, .inr _ => x ∈ D
  | .inr _, .inl y => y ∈ E
  | .inr x, .inr y => L x y

theorem extend_transitive {Y Z : Type*}
    (P : Y → Y → Prop) (D E : Set Y) (L : Z → Z → Prop)
    (hP : ∀ x y z, P x y → P y z → P x z)
    (hD : ∀ x y, P x y → y ∈ D → x ∈ D)
    (hE : ∀ x y, x ∈ E → P x y → y ∈ E)
    (hDE : ∀ x ∈ D, ∀ y ∈ E, P x y)
    (hdisj : Disjoint D E)
    (hL : ∀ x y z, L x y → L y z → L x z) :
    ∀ x y z, Extend P D E L x y → Extend P D E L y z →
      Extend P D E L x z := by
  intro x y z hxy hyz
  rcases x with x | x <;> rcases y with y | y <;>
    rcases z with z | z <;> simp only [Extend] at hxy hyz ⊢
  · exact hP _ _ _ hxy hyz
  · exact hD _ _ hxy hyz
  · exact hDE _ hxy _ hyz
  · exact hxy
  · exact hE _ _ hxy hyz
  · exact False.elim (Set.disjoint_left.mp hdisj hyz hxy)
  · exact hyz
  · exact hL _ _ _ hxy hyz

theorem strict_interval_disjoint {Y : Type*} (P : Y → Y → Prop)
    (ht : ∀ x y z, P x y → P y z → P x z)
    (a b : Y) (h : ¬ P b a) :
    Disjoint {x | P x a} {x | P b x} := by
  rw [Set.disjoint_left]
  intro x hx hy
  exact h (ht b x a hy hx)

theorem row_decision {X Y : Type*} (p : Filter X) (q : Filter Y)
    (H : Filter (X × Y)) (A : Set X) (D : Set Y) (B : Set (X × Y))
    (hp : Filter.map Prod.fst H = p)
    (hq : Filter.map Prod.snd H = q)
    (hD : D ∈ q)
    (hrow : ∀ x y, y ∈ D → ((x,y) ∈ B ↔ x ∈ A)) :
    B ∈ H ↔ A ∈ p := by
  have hd : Prod.snd ⁻¹' D ∈ H := by
    rw [← hq] at hD
    exact hD
  constructor
  · intro hb
    rw [← hp]
    change Prod.fst ⁻¹' A ∈ H
    apply Filter.mem_of_superset (Filter.inter_mem hb hd)
    rintro ⟨x,y⟩ hz
    exact (hrow x y hz.2).mp hz.1
  · intro ha
    rw [← hp] at ha
    change Prod.fst ⁻¹' A ∈ H at ha
    apply Filter.mem_of_superset (Filter.inter_mem ha hd)
    rintro ⟨x,y⟩ hz
    exact (hrow x y hz.2).mpr hz.1

#print axioms distinct_contact_impossible
#print axioms shared_contact
#print axioms extend_transitive
#print axioms strict_interval_disjoint
#print axioms row_decision

end ProximityRigidity
