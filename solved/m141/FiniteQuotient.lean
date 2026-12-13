import Mathlib
open Set
namespace FiniteQuotient

def boundedRelation {T I A : Type*} (v : I → T → A) : Set (T × T) :=
  ⋂ (t : {t : I × I × I // t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2}),
   ({p | v t.1.1 p.1 = v t.1.1 p.2} ∪
    {p | v t.1.2.1 p.1 = v t.1.2.1 p.2} ∪
    {p | v t.1.2.2 p.1 = v t.1.2.2 p.2})

theorem boundedRelation_closed {T I A : Type*} [TopologicalSpace T]
    [TopologicalSpace A] [T2Space A] (v : I → T → A)
    (hv : ∀ i, Continuous (v i)) : IsClosed (boundedRelation v) := by
  unfold boundedRelation
  apply isClosed_iInter
  intro t
  exact ((isClosed_eq ((hv _).comp continuous_fst) ((hv _).comp continuous_snd)).union
    (isClosed_eq ((hv _).comp continuous_fst) ((hv _).comp continuous_snd))).union
    (isClosed_eq ((hv _).comp continuous_fst) ((hv _).comp continuous_snd))

theorem compact_factor {T M X : Type*} [TopologicalSpace T] [CompactSpace T]
    [TopologicalSpace M] [T2Space M] [TopologicalSpace X]
    (r : T → M) (q : T → X) (hr : Continuous r) (hq : Continuous q)
    (hs : Function.Surjective r) (h : ∀ a b, r a = r b → q a = q b) :
    ∃ f : M → X, Continuous f ∧ ∀ a, f (r a) = q a := by
  classical
  let f : M → X := fun m => q (Classical.choose (hs m))
  have hf : ∀ a, f (r a) = q a := by
    intro a
    exact h _ _ (Classical.choose_spec (hs (r a)))
  refine ⟨f, ?_, hf⟩
  apply continuous_iff_isClosed.mpr
  intro s hs'
  have he : r '' (q ⁻¹' s) = f ⁻¹' s := by
    ext y
    constructor
    · rintro ⟨a,ha,rfl⟩
      change f (r a) ∈ s
      rw [hf]
      exact ha
    · intro hy
      obtain ⟨a,rfl⟩ := hs y
      exact ⟨a, by change q a ∈ s; rw [← hf a]; exact hy, rfl⟩
  rw [← he]
  exact hr.isClosedMap _ (hs'.preimage hq)

end FiniteQuotient
#print axioms FiniteQuotient.boundedRelation_closed
#print axioms FiniteQuotient.compact_factor
