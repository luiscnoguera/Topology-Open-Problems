import Mathlib
open Set
namespace LocalTrace

theorem jointWitness {I : Type*} (p : Filter I) [Filter.NeBot p]
    {A B : Set I} (hA : A ∈ p) (hB : B ∈ p) : (A ∩ B).Nonempty := by
  exact Filter.nonempty_of_mem (Filter.inter_mem hA hB)

theorem uniformTransfer {I X : Type*} (p : Filter I) [Filter.NeBot p]
    (d : I → X → ℝ) (f g : X → ℝ) (A : Set I) (x : X) (r : ℝ)
    (hA : A ∈ p) (hf : ∀ i ∈ A, |d i x - f x| ≤ r)
    (hg : ∀ ε : ℝ, 0 < ε → ∃ B ∈ p, ∀ i ∈ B, |d i x - g x| ≤ ε) :
    |g x - f x| ≤ r := by
  by_contra! h
  let ε := (|g x - f x| - r) / 2
  have he : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨B,hB,hB'⟩ := hg ε he
  obtain ⟨i,hiA,hiB⟩ := jointWitness p hA hB
  have htri : |g x - f x| ≤ |g x - d i x| + |d i x - f x| := by
    calc
      _ = |(g x - d i x) + (d i x - f x)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
  rw [abs_sub_comm (g x) (d i x)] at htri
  have ha := hf i hiA
  have hb := hB' i hiB
  dsimp [ε] at hb
  linarith

theorem uniqueLimit {I X : Type*} (p : Filter I) [Filter.NeBot p]
    (d : I → X → ℝ) (f g : X → ℝ)
    (hf : ∀ x ε, 0 < ε → ∃ A ∈ p, ∀ i ∈ A, |d i x - f x| ≤ ε)
    (hg : ∀ x ε, 0 < ε → ∃ A ∈ p, ∀ i ∈ A, |d i x - g x| ≤ ε) :
    f = g := by
  funext x
  by_contra hne
  have hp : 0 < |g x - f x| := abs_pos.mpr (sub_ne_zero.mpr (fun h => hne h.symm))
  obtain ⟨A,hA,ha⟩ := hf x (|g x - f x| / 2) (by linarith)
  have hb := uniformTransfer p d f g A x (|g x - f x| / 2) hA ha (hg x)
  linarith

end LocalTrace
#print axioms LocalTrace.jointWitness
#print axioms LocalTrace.uniformTransfer
#print axioms LocalTrace.uniqueLimit
