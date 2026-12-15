import Mathlib

namespace QuotientRecovery

theorem map_conjugate {P K : Type*} [Group P] [Group K]
    (q : P →* K) (g x : P) :
    q (g * x * g⁻¹) = q g * q x * (q g)⁻¹ := by simp

theorem joint_separation {X : Type*} {S : Set X} {A B : Type*}
    (f : X → A) (g : X → B)
    (h : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → f x ≠ f y ∨ g x ≠ g y) :
    Set.InjOn (fun x => (f x, g x)) S := by
  intro x hx y hy he
  by_contra hn
  rcases h x hx y hy hn with hf | hg
  · exact hf (congrArg Prod.fst he)
  · exact hg (congrArg Prod.snd he)

theorem split_reconstruct {P : Type*} [Group P] (p r : P) :
    (p * r⁻¹) * r = p := by group

theorem split_kernel {P K : Type*} [Group P] [Group K]
    (q : P →* K) (p r : P) (h : q p = q r) :
    q (p * r⁻¹) = 1 := by simp [h]

#print axioms map_conjugate
#print axioms joint_separation
#print axioms split_reconstruct
#print axioms split_kernel
end QuotientRecovery
