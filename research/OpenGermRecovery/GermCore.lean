import Mathlib

namespace OpenGermRecovery

open Set

/-- Two chart representatives transported from the same point agree. -/
theorem transport_unique {P : Type*} (R : P → P → Prop)
    (hs : ∀ {p q}, R p q → R q p)
    (ht : ∀ {p q r}, R p q → R q r → R p r)
    {p q r : P} (hpq : R p q) (hpr : R p r) : R q r :=
  ht (hs hpq) hpr

/-- Invariant labels have a saturated equality locus. -/
theorem saturated_agreement {X Y P : Type*} (f : X → Y)
    (R : P → P → Prop)
    (hs : ∀ {p q}, R p q → R q p)
    (ht : ∀ {p q r}, R p q → R q r → R p r)
    (s t : X → P)
    (hsInv : ∀ x x', f x = f x' → R (s x) (s x'))
    (htInv : ∀ x x', f x = f x' → R (t x) (t x'))
    {x x' : X} (he : f x = f x') (h : R (s x) (t x)) :
    R (s x') (t x') :=
  ht (ht (hs (hsInv x x' he)) h) (htInv x x' he)

/-- Countably alternating charts and orbits is closed under each operation. -/
def step {P : Type*} (chart orbit : P → Set P) (A : Set P) : Set P :=
  A ∪ {q | ∃ p ∈ A, q ∈ chart p ∨ q ∈ orbit p}

def stages {P : Type*} (chart orbit : P → Set P) (p : P) : ℕ → Set P
  | 0 => {p}
  | n + 1 => step chart orbit (stages chart orbit p n)

def hull {P : Type*} (chart orbit : P → Set P) (p : P) : Set P :=
  ⋃ n : ℕ, stages chart orbit p n

theorem seed_mem_hull {P : Type*} (chart orbit : P → Set P) (p : P) :
    p ∈ hull chart orbit p := by
  apply mem_iUnion.mpr
  exact ⟨0, by simp [stages]⟩

theorem hull_closed {P : Type*} (chart orbit : P → Set P) (p : P)
    {x y : P} (hx : x ∈ hull chart orbit p)
    (hy : y ∈ chart x ∨ y ∈ orbit x) : y ∈ hull chart orbit p := by
  obtain ⟨n, hn⟩ := mem_iUnion.mp hx
  apply mem_iUnion.mpr
  refine ⟨n + 1, ?_⟩
  change y ∈ step chart orbit (stages chart orbit p n)
  exact Or.inr ⟨x, hn, hy⟩

/-- A common upper bound for numerical constraints is equivalent to a
base bound and the active threshold constraints. -/
theorem active_threshold {L : Type*} [LinearOrder L]
    {t a c : L} : c ≤ max t a ↔ (a < c → c ≤ t) := by
  constructor
  · intro h hlt
    rcases le_max_iff.mp h with ht | ha
    · exact ht
    · exact False.elim (not_le_of_gt hlt ha)
  · intro h
    by_cases ha : c ≤ a
    · exact ha.trans (le_max_right _ _)
    · exact (h (lt_of_not_ge ha)).trans (le_max_left _ _)

def bound {L I : Type*} [CompleteLinearOrder L]
    (b : L) (a c : I → L) : L :=
  sSup {v | v = b ∨ ∃ i, v = c i ∧ a i < c i}

theorem bound_spec {L I : Type*} [CompleteLinearOrder L]
    (b : L) (a c : I → L) (t : L) :
    bound b a c ≤ t ↔ b ≤ t ∧ ∀ i, c i ≤ max t (a i) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · exact (le_sSup (show b ∈ {v | v = b ∨ ∃ i, v = c i ∧ a i < c i} from Or.inl rfl)).trans h
    · intro i
      apply active_threshold.mpr
      intro hi
      exact (le_sSup (show c i ∈ {v | v = b ∨ ∃ i, v = c i ∧ a i < c i} from Or.inr ⟨i, rfl, hi⟩)).trans h
  · rintro ⟨hb, hc⟩
    apply sSup_le
    intro v hv
    rcases hv with h | ⟨i, h, hi⟩
    · simpa [h] using hb
    · rw [h]
      exact (active_threshold.mp (hc i)) hi

theorem bound_is_admissible {L I : Type*} [CompleteLinearOrder L]
    (b : L) (a c : I → L) :
    b ≤ bound b a c ∧ ∀ i, c i ≤ max (bound b a c) (a i) :=
  (bound_spec b a c _).mp le_rfl

#print axioms transport_unique
#print axioms saturated_agreement
#print axioms seed_mem_hull
#print axioms hull_closed
#print axioms active_threshold
#print axioms bound_spec
#print axioms bound_is_admissible

end OpenGermRecovery
