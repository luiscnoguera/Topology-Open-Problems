import Mathlib
open Set Topology
namespace OscillationCarriers

theorem closedCarrierRelation {H S : Type*} [TopologicalSpace H] [TopologicalSpace S]
    (L : ℕ → Set H) (I : ℕ → Set S)
    (hL : ∀ n, IsClosed (L n)) (hI : ∀ n, IsOpen (I n)) :
    IsClosed {p : H × S | ∀ n, p.2 ∈ I n → p.1 ∈ L n} := by
  classical
  have he : {p : H × S | ∀ n, p.2 ∈ I n → p.1 ∈ L n} =
      ⋂ n, ((Prod.snd ⁻¹' I n)ᶜ ∪ Prod.fst ⁻¹' L n) := by
    ext p
    simp only [mem_setOf_eq, mem_iInter, mem_union, mem_compl_iff, mem_preimage]
    constructor
    · intro h n
      by_cases hn : p.2 ∈ I n
      · exact Or.inr (h n hn)
      · exact Or.inl hn
    · intro h n hn
      exact (h n).resolve_left (not_not.mpr hn)
  rw [he]
  exact isClosed_iInter (fun n => ((hI n).preimage continuous_snd).isClosed_compl.union
    ((hL n).preimage continuous_fst))

theorem closureOscillation {X : Type*} (A : Set (X → ℝ)) (x : X) (V : Set X)
    (e : ℝ) (ha : ∀ g ∈ A, ∀ z ∈ V, |g z - g x| ≤ e)
    (g : X → ℝ) (hg : g ∈ closure A) :
    ∀ z ∈ V, |g z - g x| ≤ e := by
  intro z hz
  have hc : IsClosed {f : X → ℝ | |f z - f x| ≤ e} :=
    isClosed_le (((continuous_apply z).sub (continuous_apply x)).abs) continuous_const
  exact closure_minimal (fun f hf => ha f hf z hz) hc hg

theorem evaluationGap (a b c e : ℝ)
    (hab : |a - b| ≤ e) (hbc : |b - c| < e) :
    |a - c| < 2 * e := by
  calc
    |a - c| = |(a - b) + (b - c)| := by ring_nf
    _ ≤ |a - b| + |b - c| := abs_add_le _ _
    _ < 2 * e := by linarith
end OscillationCarriers

#print axioms OscillationCarriers.closedCarrierRelation
#print axioms OscillationCarriers.closureOscillation
#print axioms OscillationCarriers.evaluationGap
