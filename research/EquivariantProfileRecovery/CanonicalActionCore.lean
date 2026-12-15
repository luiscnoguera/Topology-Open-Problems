import Mathlib

namespace CanonicalActionRecovery

theorem greatest_restrict {A : Type*} [Preorder A] (S T : Set A)
    (h : T ⊆ S) (k : A) (hk : ∀ x ∈ S, x ≤ k) :
    ∀ x ∈ T, x ≤ k :=
  fun x hx => hk x (h hx)

theorem least_restrict {A : Type*} [Preorder A] (S T : Set A)
    (h : T ⊆ S) (k : A) (hk : ∀ x ∈ S, k ≤ x) :
    ∀ x ∈ T, k ≤ x :=
  fun x hx => hk x (h hx)

theorem minimal_restrict {A : Type*} [Preorder A] (S T : Set A)
    (h : T ⊆ S) (k : A) (hk : ∀ x ∈ S, x ≤ k → k ≤ x) :
    ∀ x ∈ T, x ≤ k → k ≤ x :=
  fun x hx hle => hk x (h hx) hle

theorem safe_pair_test {A : Type*} (C : Set (A × A) → Set (A × A))
    (adm : Set (A × A) → Prop) (R : Set (A × A))
    (hinc : ∀ S, S ⊆ C S)
    (hmin : ∀ S T, adm T → S ⊆ T → C S ⊆ T)
    (hdown : ∀ S T, S ⊆ T → adm T → adm S) :
    (∀ T, adm T → T ⊆ R) ↔
      ∀ p : A × A, adm (C {p}) → p ∈ R := by
  constructor
  · intro h p hp
    exact h (C {p}) hp (hinc {p} (by simp))
  · intro h T hT p hp
    have hs : ({p} : Set (A × A)) ⊆ T := by
      simpa using hp
    exact h p (hdown _ T (hmin _ T hT hs) hT)

theorem singleton_fiber_transport {A B : Type*}
    (f : A → B) (u v : A → A) (t : B → B)
    (hu : ∀ a, v (u a) = a) (hv : ∀ a, u (v a) = a)
    (hf : ∀ a, f (v a) = t (f a))
    (x : A) (hx : ∀ z, f z = f x → z = x)
    (y : A) (hy : f y = f (u x)) : y = u x := by
  have he : f (v y) = f x := by
    rw [hf, hy, ← hf, hu]
  have hz := hx (v y) he
  calc
    y = u (v y) := (hv y).symm
    _ = u x := congrArg u hz

#print axioms greatest_restrict
#print axioms least_restrict
#print axioms minimal_restrict
#print axioms safe_pair_test
#print axioms singleton_fiber_transport
end CanonicalActionRecovery
