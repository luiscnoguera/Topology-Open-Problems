import Mathlib
open Set Filter Topology

def Admissible {A : Type*} (R : A → A → Prop) (z : ℕ → A) : Prop :=
  ∀ n, R (z n) (z (n+1))

def prepend {A : Type*} (p : A) (z : ℕ → A) : ℕ → A
  | 0 => p
  | n+1 => z n

theorem prependAdmissible {A : Type*} (R : A → A → Prop) (p : A)
    (z : ℕ → A) (hz : Admissible R z) (hj : R p (z 0)) :
    Admissible R (prepend p z) := by
  intro n
  cases n with
  | zero => exact hj
  | succ n => exact hz n

theorem tailAfterPrepend {A : Type*} (p : A) (z : ℕ → A) :
    (fun n => prepend p z (n+1)) = z := rfl

theorem headTailInjective {A : Type*} (x y : ℕ → A)
    (h0 : x 0 = y 0) (ht : ∀ n, x (n+1) = y (n+1)) : x = y := by
  funext n
  cases n with
  | zero => exact h0
  | succ n => exact ht n

theorem stageLimitMembership {X : Type*} [TopologicalSpace X]
    {s : Set X} (hs : IsClosed s) {u : ℕ → X} {x : X}
    (hu : Tendsto u atTop (𝓝 x)) (hm : ∀ᶠ n in atTop, u n ∈ s) :
    x ∈ s := hs.mem_of_tendsto hu hm

#print axioms prependAdmissible
#print axioms tailAfterPrepend
#print axioms headTailInjective
#print axioms stageLimitMembership
