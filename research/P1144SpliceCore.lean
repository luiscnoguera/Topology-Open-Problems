import Lean

/-! A standalone reversible-map model of the temporal splice.
The joint continuity and Filippov compactness arguments are written separately. -/
namespace P1144SpliceCore

structure Reversible (X : Type) where
  forward : X → X
  backward : X → X
  left : ∀ x, backward (forward x) = x
  right : ∀ x, forward (backward x) = x

def rev {X : Type} (A : Reversible X) : Reversible X :=
  ⟨A.backward, A.forward, A.right, A.left⟩

def compose {X : Type} (A B : Reversible X) : Reversible X where
  forward := fun x => B.forward (A.forward x)
  backward := fun x => A.backward (B.backward x)
  left := by
    intro x
    rw [B.left, A.left]
  right := by
    intro x
    rw [A.right, B.right]

def splice {T X : Type} (A B : T → Reversible X)
    (s t : T) (before : Bool) : Reversible X :=
  if before then A t else compose (compose (A s) (rev (B s))) (B t)

theorem splice_before {T X : Type} (A B : T → Reversible X)
    (s t : T) (x : X) :
    (splice A B s t true).forward x = (A t).forward x := by
  rfl

theorem splice_after {T X : Type} (A B : T → Reversible X)
    (s t : T) (x : X) :
    (splice A B s t false).forward x =
      (B t).forward ((B s).backward ((A s).forward x)) := by
  rfl

theorem splice_seam {T X : Type} (A B : T → Reversible X)
    (s : T) (x : X) :
    (splice A B s s false).forward x =
      (splice A B s s true).forward x := by
  rw [splice_after, splice_before, (B s).right]

theorem splice_no_collision {T X : Type} (A B : T → Reversible X)
    (s t : T) (before : Bool) (x y : X)
    (h : (splice A B s t before).forward x =
         (splice A B s t before).forward y) : x = y := by
  have h' := congrArg (splice A B s t before).backward h
  rw [(splice A B s t before).left,
      (splice A B s t before).left] at h'
  exact h'

theorem splice_protected {T X : Type} (A B : T → Reversible X)
    (s t : T) (before : Bool) (x : X)
    (h : ∀ u, (A u).forward x = (B u).forward x) :
    (splice A B s t before).forward x = (A t).forward x := by
  cases before with
  | false =>
    rw [splice_after, h s, (B s).left]
    exact (h t).symm
  | true => exact splice_before A B s t x

def normalize {T X : Type} (G : T → Reversible X) (a t : T) : Reversible X :=
  compose (rev (G a)) (G t)

theorem normalized_track {T X : Type} (G : T → Reversible X)
    (a t : T) (x : X) :
    (normalize G a t).forward ((G a).forward x) = (G t).forward x := by
  change (G t).forward ((G a).backward ((G a).forward x)) = _
  rw [(G a).left]

theorem normalized_identity {T X : Type} (G : T → Reversible X)
    (a : T) (x : X) : (normalize G a a).forward x = x := by
  change (G a).forward ((G a).backward x) = x
  exact (G a).right x

#print axioms splice_before
#print axioms splice_after
#print axioms splice_seam
#print axioms splice_no_collision
#print axioms splice_protected
#print axioms normalized_track
#print axioms normalized_identity
end P1144SpliceCore
