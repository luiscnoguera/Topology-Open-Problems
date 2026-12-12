import Mathlib

namespace BridgeReformulationCertificate
universe u v w i j

/-- Recover the answer on realized codes exactly when it is constant on fibers.
Unrealized codes do not need default answers. -/
theorem factorsOnRange_iff {A : Type u} {S : Type v} {D : Type w}
    (encode : A → S) (answer : A → D) :
    (∃ decode : Set.range encode → D,
      ∀ a, decode ⟨encode a, ⟨a,rfl⟩⟩ = answer a) ↔
    (∀ a b, encode a = encode b → answer a = answer b) := by
  classical
  constructor
  · rintro ⟨decode,h⟩ a b he
    have he' : (⟨encode a,⟨a,rfl⟩⟩ : Set.range encode) = ⟨encode b,⟨b,rfl⟩⟩ :=
      Subtype.ext he
    rw [← h a, ← h b, he']
  · intro h
    let representative (s : Set.range encode) := s.property.choose
    have hrep (s : Set.range encode) : encode (representative s) = s.val :=
      s.property.choose_spec
    refine ⟨fun s => answer (representative s),fun a => ?_⟩
    exact h _ _ (hrep ⟨encode a,⟨a,rfl⟩⟩)

/-- Choosing a repair is exactly hitting every disagreement invisible to the
initial observations. Equal-answer collisions impose no constraints. -/
theorem refinement_hits_disagreements {A : Type u} {S : Type v} {D : Type w}
    {I : Type i} {V : Type j} (encode : A → S) (answer : A → D)
    (feature : I → A → V) (chosen : Set I) :
    (∀ a b, encode a = encode b → (∀ k ∈ chosen, feature k a = feature k b) →
      answer a = answer b) ↔
    (∀ a b, encode a = encode b → answer a ≠ answer b →
      ∃ k ∈ chosen, feature k a ≠ feature k b) := by
  classical
  constructor
  · intro h a b he ha
    by_contra! hn
    exact ha (h a b he hn)
  · intro h a b he hf
    by_contra hn
    obtain ⟨k,hk,hneq⟩ := h a b he hn
    exact hneq (hf k hk)

/-- Every iterate is below every closed upper bound of the seed. -/
theorem stable_iterate_least {A : Type u} [Preorder A] (step : A → A)
    (hmon : Monotone step) (seed stop : A) (n : ℕ)
    (hseed : seed ≤ stop) (hstop : step stop ≤ stop) :
    (step^[n]) seed ≤ stop := by
  induction n with
  | zero => simpa using hseed
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (hmon ih).trans hstop

/-- At a stable stage, inflationarity along the orbit makes that iterate the
least closed upper bound. The hypothesis does not assert finite stabilization. -/
theorem fixed_iterate_isLeast {A : Type u} [Preorder A] (step : A → A)
    (hmon : Monotone step) (seed : A) (n : ℕ) (hgrow : seed ≤ step seed)
    (hfixed : step ((step^[n]) seed) ≤ (step^[n]) seed) :
    IsLeast {x | seed ≤ x ∧ step x ≤ x} ((step^[n]) seed) := by
  have hs : ∀ k, seed ≤ (step^[k]) seed := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hgrow.trans (hmon ih)
  refine ⟨⟨hs n,hfixed⟩,?_⟩
  intro y hy
  exact stable_iterate_least step hmon seed y n hy.1 hy.2

#print axioms factorsOnRange_iff
#print axioms refinement_hits_disagreements
#print axioms stable_iterate_least
#print axioms fixed_iterate_isLeast
end BridgeReformulationCertificate
