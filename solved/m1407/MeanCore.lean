import Mathlib

open Set

namespace M1407
set_option autoImplicit false
set_option warningAsError true

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- The local step of Banakh--Bonnet--Kubis: an isolated remainder
point is captured by all nearby points of the dense discrete part.
The propagation premise is supplied by the countable club selection. -/
theorem local_capture (m : X → X → X)
    (hs : ∀ x y, m x y = m y x) (hi : ∀ x, m x x = x)
    (hc : ∀ x, Continuous (m x))
    (D R C : Set X) (hcover : ∀ x, x ∈ D ∨ x ∈ R)
    (a : X) (ha : ∃ O : Set X, IsOpen O ∧ a ∈ O ∧ O ∩ R ⊆ {a})
    (hactive : ∃ c ∈ C, m c a ≠ a)
    (hprop : ∀ d ∈ D, ∀ b ∈ D, m d a = b → ∀ c ∈ C, m d c = b) :
    ∃ V : Set X, IsOpen V ∧ a ∈ V ∧ ∀ d ∈ V ∩ D, m d a = a := by
  classical
  obtain ⟨O,hO,haO,hiso⟩ := ha
  obtain ⟨c,hcC,hne⟩ := hactive
  obtain ⟨P,Q,hP,hQ,hcP,haQ,hd⟩ := t2_separation hne
  let V := (m c ⁻¹' P) ∩ (m a ⁻¹' (Q ∩ O))
  have hV : IsOpen V := (hP.preimage (hc c)).inter ((hQ.inter hO).preimage (hc a))
  have haV : a ∈ V := ⟨hcP,by simpa only [mem_preimage, hi] using And.intro haQ haO⟩
  refine ⟨V,hV,haV,?_⟩
  intro d hdV
  have hcd : m c d ∈ P := hdV.1.1
  have had : m a d ∈ Q ∩ O := hdV.1.2
  rcases hcover (m d a) with hb | hb
  · have he := hprop d hdV.2 (m d a) hb rfl c hcC
    have hsame : m c d = m a d := (hs c d).trans (he.trans (hs d a))
    exact False.elim (Set.disjoint_left.mp hd hcd (hsame.symm ▸ had.1))
  · have hmem : m d a ∈ O ∩ R := ⟨(hs a d) ▸ had.2,hb⟩
    exact hiso hmem

omit [T2Space X] in
/-- A dense part captured on one neighbourhood puts its remainder
point in the closure of the common capturing set. -/
theorem capture_closure (D B V : Set X) (hD : Dense D)
    (hV : IsOpen V) (a : X) (haV : a ∈ V)
    (hcap : V ∩ D ⊆ B) : a ∈ closure B := by
  apply mem_closure_iff.mpr
  intro U hU haU
  obtain ⟨x,hx,hxd⟩ := mem_closure_iff.mp (hD a) (U ∩ V) (hU.inter hV) ⟨haU,haV⟩
  exact ⟨x,hx.1,hcap ⟨hx.2,hxd⟩⟩

/-- The final collision: the same capturing set cannot accumulate at
two distinct members of the club. -/
theorem club_collision (m : X → X → X)
    (hs : ∀ x y, m x y = m y x) (hc : ∀ x, Continuous (m x))
    (B C : Set X) (hfix : ∀ c ∈ C, ∀ b ∈ B, m c b = c)
    (x y : X) (hxC : x ∈ C) (hyC : y ∈ C)
    (hxB : x ∈ closure B) (hyB : y ∈ closure B) : x = y := by
  have hclosed (c : X) : IsClosed {z | m c z = c} :=
    isClosed_eq (hc c) continuous_const
  have hxy : m x y = x := closure_minimal (hfix x hxC) (hclosed x) hyB
  have hyx : m y x = y := closure_minimal (hfix y hyC) (hclosed y) hxB
  exact hxy.symm.trans ((hs x y).trans hyx)

omit [TopologicalSpace X] [T2Space X] in
/-- Commutativity also ensures that at most one club point can be
inactive. This is the unboundedness bridge. -/
theorem inactive_unique (m : X → X → X) (hs : ∀ x y, m x y = m y x)
    (C : Set X) (x y : X) (hx : x ∈ C) (hy : y ∈ C)
    (hxi : ∀ c ∈ C, m c x = x) (hyi : ∀ c ∈ C, m c y = y) : x = y :=
  (hxi y hy).symm.trans ((hs y x).trans (hyi x hx))

#print axioms local_capture
#print axioms capture_closure
#print axioms club_collision
#print axioms inactive_unique
end M1407
