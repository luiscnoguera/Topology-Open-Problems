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
  | nil => simp [zero]
  | @step j k n _ e ih =>
    rw [Nat.succ_mul]
    exact Nat.le_trans (tri i j k) (Nat.add_le_add ih (edge j k e))

#print axioms synchronize
#print axioms through_pivot
#print axioms patch_roundtrip
#print axioms patch_fixed
#print axioms walk_budget
end P1144Routing

/- A block is a connected forbidden piece, or a singleton boundary pin.
   le i j means the boundary interval of i lies inside that of j. -/
namespace P1144Disk
variable {B I V : Type} (idx : B → I) (hit : B → V → Prop)
    (le : I → I → Prop) (pos neg : B → Prop)

inductive Forced (idx : B → I) (hit : B → V → Prop)
    (le : I → I → Prop) (pos : B → Prop) : B → Prop where
  | seed {b} : pos b → Forced idx hit le pos b
  | push {b c v} : Forced idx hit le pos b → hit b v → hit c v →
      le (idx b) (idx c) → Forced idx hit le pos c

def Bits (f : I → V → Prop) : Prop :=
  (∀ b v, pos b → hit b v → f (idx b) v) ∧
  (∀ b v, neg b → hit b v → ¬ f (idx b) v) ∧
  (∀ b v w, hit b v → hit b w → f (idx b) v → f (idx b) w) ∧
  (∀ i j v, le i j → f i v → f j v) ∧
  (∀ i j v, f i v → f j v → le i j ∨ le j i)

def Clear : Prop :=
  (∀ b v, Forced idx hit le pos b → hit b v → ¬ neg b) ∧
  (∀ b c v, Forced idx hit le pos b → Forced idx hit le pos c →
    hit b v → hit c v → le (idx b) (idx c) ∨ le (idx c) (idx b))

theorem disk_bits_iff
    (refl : ∀ i, le i i)
    (trans : ∀ i j k, le i j → le j k → le i k)
    (tree : ∀ i j k, le i j → le i k → le j k ∨ le k j) :
    Clear idx hit le pos neg ↔ ∃ f, Bits idx hit le pos neg f := by
  constructor
  · rintro ⟨safe, chain⟩
    refine ⟨fun i v => ∃ b, Forced idx hit le pos b ∧ hit b v ∧ le (idx b) i,
      ?_, ?_, ?_, ?_, ?_⟩
    · exact fun b v p h => ⟨b, .seed p, h, refl _⟩
    · rintro b v n h ⟨a, ha, av, ab⟩
      exact safe b v (.push ha av h ab) h n
    · rintro b v w bv bw ⟨a, ha, av, ab⟩
      exact ⟨b, .push ha av bv ab, bw, refl _⟩
    · rintro i j v ij ⟨b, hb, bv, bi⟩
      exact ⟨b, hb, bv, trans _ _ _ bi ij⟩
    · rintro i j v ⟨a, ha, av, ai⟩ ⟨b, hb, bv, bj⟩
      rcases chain a b v ha hb av bv with ab | ba
      · exact tree _ _ _ ai (trans _ _ _ ab bj)
      · exact tree _ _ _ (trans _ _ _ ba ai) bj
  · rintro ⟨f, seed, low, constBit, up, chain⟩
    have sound : ∀ b, Forced idx hit le pos b → ∀ v, hit b v → f (idx b) v := by
      intro b h
      induction h with
      | seed p => exact fun v hv => seed _ v p hv
      | push _ bv cv bc ih =>
        exact fun w cw => constBit _ _ w cv cw (up _ _ _ bc (ih _ bv))
    exact ⟨fun b v hb hv n => low b v n hv (sound b hb v hv),
      fun a b v ha hb av bv => chain _ _ _ (sound a ha v av) (sound b hb v bv)⟩

#print axioms disk_bits_iff
end P1144Disk
