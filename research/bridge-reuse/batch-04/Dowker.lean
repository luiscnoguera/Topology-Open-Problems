import Mathlib
open Set
namespace BridgeReuse.Dowker

def Separates {X : Type*} (F : Set (X → ℝ)) (A : Set X) (x : X) : Prop :=
  ∃ f ∈ F, f x = 1 ∧ ∀ a ∈ A, f a = 0

theorem separates_iff_not_mem_closure {X : Type*} [TopologicalSpace X]
    {F : Set (X → ℝ)} (hF : ∀ f ∈ F, Continuous f)
    (hPatch : ∀ U : Set X, IsOpen U → ∀ x ∈ U,
      ∃ f ∈ F, f x = 1 ∧ ∀ z ∉ U, f z = 0)
    (A : Set X) (x : X) :
    Separates F A x ↔ x ∉ closure A := by
  constructor
  · rintro ⟨f, hf, hfx, hfA⟩ hxc
    have hc : IsClosed (f ⁻¹' ({0} : Set ℝ)) := isClosed_singleton.preimage (hF f hf)
    have hz : f x = 0 := closure_minimal hfA hc hxc
    exact one_ne_zero (hfx.symm.trans hz)
  · intro hx
    obtain ⟨f, hf, hf1, hf0⟩ := hPatch (closure A)ᶜ isClosed_closure.isOpen_compl x hx
    exact ⟨f, hf, hf1, fun a ha => hf0 a (fun h => h (subset_closure ha))⟩

theorem rank_obstruction_iff {X : Type*} [TopologicalSpace X] (c : X → ℕ) :
    (∀ d : X → ℕ, (∀ x, c x ≤ d x) →
      ∃ n x, n < c x ∧ x ∈ closure {y | d y ≤ n}) ↔
    ¬ ∃ K : ℕ → Set X, Monotone K ∧
      (∀ n, IsClosed (K n)) ∧ (∀ n, K n ⊆ {y | c y ≤ n}) ∧ (∀ x, ∃ n, x ∈ K n) := by
  classical
  constructor
  · intro h
    rintro ⟨K, hmono, hK, hsub, hcov⟩
    let d : X → ℕ := fun x => Nat.find (hcov x)
    have hdK (x : X) : x ∈ K (d x) := Nat.find_spec (hcov x)
    have hcd (x : X) : c x ≤ d x := hsub _ (hdK x)
    obtain ⟨n, x, hn, hx⟩ := h d hcd
    have hp : {y | d y ≤ n} ⊆ K n := fun y hy => hmono hy (hdK y)
    exact (not_le_of_lt hn) (hsub n (closure_minimal hp (hK n) hx))
  · intro h d hd
    by_contra! hn
    apply h
    refine ⟨fun n => closure {y | d y ≤ n}, ?_, fun _ => isClosed_closure, ?_, ?_⟩
    · intro n m hnm
      exact closure_mono (fun x hx => le_trans (show d x ≤ n from hx) hnm)
    · intro n x hx
      exact le_of_not_gt (fun hh => hn n x hh hx)
    · intro x
      exact ⟨d x, subset_closure (show d x ≤ d x from le_rfl)⟩

#print axioms separates_iff_not_mem_closure
#print axioms rank_obstruction_iff
end BridgeReuse.Dowker

namespace BridgeReuse.Dowker

def MaskSep {X I : Type*} (L R : I → Set X) (A : Set X) (x : X) : Prop :=
  ∃ i, A ⊆ L i ∧ x ∈ R i

theorem maskSep_iff_not_mem_closure {X I : Type*} [TopologicalSpace X]
    {L R : I → Set X} (hR : ∀ i, IsOpen (R i)) (hLR : ∀ i, Disjoint (L i) (R i))
    (hPatch : ∀ U : Set X, IsOpen U → ∀ x ∈ U, MaskSep L R Uᶜ x)
    (A : Set X) (x : X) :
    MaskSep L R A x ↔ x ∉ closure A := by
  constructor
  · rintro ⟨i, hiA, hix⟩ hxc
    obtain ⟨y, hyR, hyA⟩ := mem_closure_iff.1 hxc (R i) (hR i) hix
    exact Set.disjoint_left.1 (hLR i) (hiA hyA) hyR
  · intro hx
    obtain ⟨i, hiL, hiR⟩ := hPatch (closure A)ᶜ isClosed_closure.isOpen_compl x hx
    exact ⟨i, subset_closure.trans (by simpa only [compl_compl] using hiL), hiR⟩

theorem mask_patch_from_finite {X I : Type*} [t : TopologicalSpace X]
    {L R : I → Set X} (ht : t = TopologicalSpace.generateFrom (range R))
    (hfin : ∀ S : Set (Set X), S.Finite → S ⊆ range R →
      ∀ x ∈ ⋂₀ S, MaskSep L R (⋂₀ S)ᶜ x)
    {U : Set X} (hU : IsOpen U) {x : X} (hx : x ∈ U) :
    MaskSep L R Uᶜ x := by
  obtain ⟨V, ⟨S, ⟨hSf, hSR⟩, rfl⟩, hxV, hVU⟩ :=
    (TopologicalSpace.isTopologicalBasis_of_subbasis ht).exists_subset_of_mem_open hx hU
  obtain ⟨i, hiL, hiR⟩ := hfin S hSf hSR x hxV
  exact ⟨i, (Set.compl_subset_compl_of_subset hVU).trans hiL, hiR⟩

#print axioms maskSep_iff_not_mem_closure
#print axioms mask_patch_from_finite
end BridgeReuse.Dowker
