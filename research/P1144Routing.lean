import Std

/- Algebra inside the P1144 routing proof. No topology is encoded here. -/
namespace P1144Routing

variable {X T I : Type}

def route (unread read parent : X → X) (x : X) : X :=
  unread (read (parent x))

theorem synchronize (readChild unreadChild readParent parent : X → X)
    (x : X) (covered : readChild (unreadChild (readParent (parent x))) =
      readParent (parent x)) :
    readChild (route unreadChild readParent parent x) = readParent (parent x) :=
  covered

theorem through_pivot (A B : T → X → X) (p : T)
    (u h k : X → X) (x : X) (good : (T → X) → (T → X) → Prop)
    (covered : B p (u (A p (h x))) = A p (h x))
    (retained : k x = route u (A p) h x)
    (test : ∀ y z, A p y = B p z → good (fun t => A t y) (fun t => B t z)) :
    good (fun t => A t (h x)) (fun t => B t (k x)) := by
  apply test
  rw [retained]
  exact (synchronize (B p) u (A p) h x covered).symm

-- Pointwise union of ambient corrections supported in disjoint open sets.

section
variable (S : X → Prop) [DecidablePred S]

def join (f g : X → X) (x : X) := if S x then f x else g x

theorem patch_roundtrip (f g fi gi : X → X)
    (stay : ∀ x, S x → S (f x)) (away : ∀ x, ¬ S x → ¬ S (g x))
    (left : ∀ x, fi (f x) = x) (right : ∀ x, gi (g x) = x) (x : X) :
    join S fi gi (join S f g x) = x := by
  by_cases hx : S x
  · simp only [join, if_pos hx, if_pos (stay x hx), left]
  · simp only [join, if_neg hx, if_neg (away x hx), right]

theorem patch_fixed (f g : X → X) (x : X)
    (hf : f x = x) (hg : g x = x) : join S f g x = x := by
  simp [join, hf, hg]
end

-- Apply at one label, with I restricted to the charts valid there.
inductive Walk (R : I → I → Prop) : I → I → Nat → Prop where
  | nil (i : I) : Walk R i i 0
  | step {i j k : I} {n : Nat} :
      Walk R i j n → R j k → Walk R i k (n + 1)

theorem walk_budget {R : I → I → Prop} (d : I → I → Nat)
    (zero : ∀ i, d i i = 0) (tri : ∀ i j k, d i k ≤ d i j + d j k)
    (b : Nat) (edge : ∀ i j, R i j → d i j ≤ b)
    {i k : I} {n : Nat} (w : Walk R i k n) : d i k ≤ n * b := by
  induction w with
  | nil i => simp [zero]
  | @step i j k n _ e ih =>
    rw [Nat.succ_mul]
    exact Nat.le_trans (tri i j k) (Nat.add_le_add ih (edge j k e))

#print axioms synchronize
#print axioms through_pivot
#print axioms patch_roundtrip
#print axioms patch_fixed
#print axioms walk_budget
end P1144Routing
