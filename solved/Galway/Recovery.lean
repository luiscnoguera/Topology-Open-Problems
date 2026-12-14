-- Luis Noguera. Chapter 63, Q4.2 and Q4.3. Lean core only.
namespace Galway
variable {X Y : Type} (f : X → X) (g : Y → Y)

/-- Agreement propagated from a spine through matched child lists. -/
theorem propagate (depth : X → Nat) (base : ∀ x, depth x = 0 → Prop)
    (down : ∀ x, depth x ≠ 0 → depth (f x) < depth x)
    (P : X → Prop) (start : ∀ x h, base x h → P x)
    (init : ∀ x h, base x h)
    (step : ∀ x, depth x ≠ 0 → P (f x) → P x) (x : X) : P x := by
  by_cases h : depth x = 0
  · exact start x h (init x h)
  · exact step x h (propagate depth base down P start init step (f x))
termination_by depth x
decreasing_by exact down x h

theorem recover (depth : X → Nat)
    (down : ∀ x, depth x ≠ 0 → depth (f x) < depth x)
    (F : X → Y) (H : Y → X)
    (root : ∀ x, depth x = 0 → H (F x) = x)
    (child : ∀ x, depth x ≠ 0 → H (F (f x)) = f x → H (F x) = x) :
    ∀ x, H (F x) = x :=
  propagate f depth (fun _ _ => True) down (fun x => H (F x) = x)
    (fun x h _ => root x h) (fun _ _ => trivial) child

-- Pointed transitive actions represented by orbit enumeration maps.
theorem orbitLift {I : Type} (a : I → X) (b : I → Y)
    (onto : ∀ x, ∃ i, a i = x)
    (same : ∀ i j, a i = a j ↔ b i = b j) :
    ∃ F : X → Y, (∀ i, F (a i) = b i) ∧ (∀ x y, F x = F y → x = y) := by
  let s := fun x => Classical.choose (onto x)
  have hs : ∀ x, a (s x) = x := fun x => Classical.choose_spec (onto x)
  refine ⟨fun x => b (s x), fun i => (same _ _).mp (hs (a i)), ?_⟩
  intro x y h
  exact (hs x).symm.trans (((same (s x) (s y)).mpr h).trans (hs y))

#print axioms propagate
#print axioms recover
#print axioms orbitLift
end Galway

namespace Galway
variable {X Y : Type} (f : X → X) (g : Y → Y)
-- A color-matched child can be chosen using its parent's image.
theorem extend (depth : X → Nat)
    (down : ∀ x, depth x ≠ 0 → depth (f x) < depth x)
    (R : X → Y → Prop) (seed : X → Y)
    (initial : ∀ x, depth x = 0 → R x (seed x))
    (closed : ∀ x, depth x = 0 → depth (f x) = 0)
    (spine : ∀ x, depth x = 0 → g (seed x) = seed (f x))
    (pick : X → Y → Y)
    (edge : ∀ x y, depth x ≠ 0 → R (f x) y →
      R x (pick x y) ∧ g (pick x y) = y) :
    ∃ F : X → Y, (∀ x, R x (F x)) ∧ (∀ x, g (F x) = F (f x)) ∧
      (∀ x, depth x ≠ 0 → F x = pick x (F (f x))) ∧
      (∀ x, depth x = 0 → F x = seed x) := by
  let fuel := fun n => Nat.rec (motive := fun _ => X → Y) seed
    (fun _ prev x => if depth x = 0 then seed x else pick x (prev (f x))) n
  have stable : ∀ n x, depth x ≤ n → fuel n x = fuel (depth x) x := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      cases n with
      | zero =>
      intro x h
      rw [Nat.eq_zero_of_le_zero h]
      | succ n =>
      intro x h
      cases hx : depth x with
      | zero =>
        change (if depth x = 0 then seed x else pick x (fuel n (f x))) = seed x
        rw [if_pos hx]
      | succ k =>
        have hn : depth x ≠ 0 := by omega
        have hd := down x hn
        change (if depth x = 0 then seed x else pick x (fuel n (f x))) =
          (if depth x = 0 then seed x else pick x (fuel k (f x)))
        rw [if_neg hn, if_neg hn, ih n (by omega) (f x) (by omega)]
        rw [ih k (by omega) (f x) (by omega)]
  let build := fun x => fuel (depth x) x
  have start : ∀ x, depth x = 0 → build x = seed x := by
    intro x h
    unfold build
    rw [h]
    rfl
  have next : ∀ x, depth x ≠ 0 → build x = pick x (build (f x)) := by
    intro x h
    have hd := down x h
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero h
    unfold build
    rw [hk]
    change (if depth x = 0 then seed x else pick x (fuel k (f x))) = _
    rw [if_neg h, stable k (f x) (by omega)]
  have ok : ∀ x, R x (build x) := by
    refine propagate f depth (fun _ _ => True) down (fun x => R x (build x)) ?_ (fun _ _ => trivial) ?_
    · intro x h _
      rw [start x h]
      exact initial x h
    · intro x h ih
      rw [next x h]
      exact (edge x _ h ih).1
  refine ⟨build, ok, ?_, next, start⟩
  intro x
  by_cases h : depth x = 0
  · rw [start x h, start _ (closed x h), spine x h]
  · rw [next x h]
    exact (edge x _ h (ok (f x))).2
#print axioms extend
end Galway
