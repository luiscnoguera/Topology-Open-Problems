import Mathlib

namespace M1042

open Set

/-- Finite-index stabilizers cannot pass a finite nonseparability test. -/
theorem orbit_obstruction {G X : Type*} [Group G] [MulAction G X]
    (S : Set G) (w : G)
    (hbad : ∀ K : Subgroup G, K.FiniteIndex → S ⊆ K → w ∈ K)
    (x : X) (hfix : ∀ s ∈ S, s • x = x) (hmove : w • x ≠ x) :
    ¬ Finite (MulAction.orbit G x) := by
  intro h
  letI : Finite (MulAction.orbit G x) := h
  letI : Finite (G ⧸ MulAction.stabilizer G x) :=
    Finite.of_equiv _ (MulAction.orbitEquivQuotientStabilizer G x)
  have hi : (MulAction.stabilizer G x).FiniteIndex :=
    Subgroup.finiteIndex_of_finite_quotient _
  have hs : S ⊆ MulAction.stabilizer G x := by
    intro s hS
    exact MulAction.mem_stabilizer_iff.mpr (hfix s hS)
  exact hmove (MulAction.mem_stabilizer_iff.mp
    (hbad (MulAction.stabilizer G x) hi hs))

/-- The original coset action realizes the obstructing finite tests. -/
theorem coset_witness {G : Type*} [Group G]
    (S : Set G) (H : Subgroup G) (w : G)
    (hS : S ⊆ H) (hw : w ∉ H) :
    ∃ x : G ⧸ H, (∀ s ∈ S, s • x = x) ∧ w • x ≠ x := by
  refine ⟨((1 : G) : G ⧸ H), ?_, ?_⟩
  · intro s hs
    apply MulAction.mem_stabilizer_iff.mp
    rw [MulAction.stabilizer_quotient]
    exact hS hs
  · intro h
    have hm := MulAction.mem_stabilizer_iff.mpr h
    rw [MulAction.stabilizer_quotient] at hm
    exact hw hm

/-- Finite word observations transfer if every step along the original
    trajectory is retained. This is the pointwise topology test. -/
def evalWord {A X : Type*} (f : A → X → X) : List A → X → X
  | [], x => x
  | a :: t, x => evalWord f t (f a x)

def agreesAlong {A X : Type*} (f g : A → X → X) : List A → X → Prop
  | [], _ => True
  | a :: t, x => f a x = g a x ∧ agreesAlong f g t (f a x)

theorem recover_word {A X : Type*} (f g : A → X → X)
    (l : List A) (x : X) (h : agreesAlong f g l x) :
    evalWord f l x = evalWord g l x := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih =>
    change f a x = g a x ∧ agreesAlong f g l (f a x) at h
    change evalWord f l (f a x) = evalWord g l (g a x)
    rw [← h.1]
    exact ih (f a x) h.2

/-- Diagonal compatibility converts a relation at the base point
    to a relation on every point of the left orbit. -/
theorem relation_on_left_orbit {G X : Type*} [Group G] [MulAction (G × G) X]
    (x : X) (r : G) (hd : ∀ g : G, (g,g) • x = x)
    (hr : (r, (1 : G)) • x = x) (g : G) :
    (r, (1 : G)) • ((g, (1 : G)) • x) = (g, (1 : G)) • x := by
  have he : (g, (1 : G)) • x = ((1 : G), g⁻¹) • x := by
    calc
      (g, (1 : G)) • x = ((1 : G), g⁻¹) • ((g,g) • x) := by
        rw [smul_smul]
        simp
      _ = _ := by rw [hd g]
  rw [he, smul_smul]
  calc
    ((r, (1 : G)) * ((1 : G), g⁻¹)) • x =
      (((1 : G), g⁻¹) * (r, (1 : G))) • x := by simp
    _ = ((1 : G), g⁻¹) • x := by rw [← smul_smul, hr]

end M1042

#print axioms M1042.orbit_obstruction
#print axioms M1042.coset_witness
#print axioms M1042.recover_word
#print axioms M1042.relation_on_left_orbit
