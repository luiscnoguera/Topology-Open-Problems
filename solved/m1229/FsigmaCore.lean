import Mathlib

open Set
namespace FsigmaRecovery

variable {X : Type*} [TopologicalSpace X]

/-- Point-finite refinements of ambient open covers of a subset. -/
def CoverMC (A : Set X) : Prop :=
  ∀ U : Set (Set X), (∀ u ∈ U, IsOpen u) →
    (∀ x ∈ A, ∃ u ∈ U, x ∈ u) →
    ∃ V : Set (Set X), (∀ v ∈ V, IsOpen v) ∧
      (∀ x ∈ A, ∃ v ∈ V, x ∈ v) ∧
      (∀ v ∈ V, ∃ u ∈ U, v ⊆ u) ∧
      (∀ x ∈ A, {v | v ∈ V ∧ x ∈ v}.Finite)

/-- Cut each stage by the preceding closed layer. -/
theorem recover_Fsigma (A : Set X) (F : ℕ → Set X)
    (hF : ∀ n, IsClosed (F n)) (hm : Monotone F)
    (hFA : ∀ n, F n ⊆ A)
    (hfirst : ∀ x ∈ A, ∃ n, x ∈ F (n+1) ∧ x ∉ F n)
    (hB : CoverMC (univ : Set X)) : CoverMC A := by
  classical
  intro U ho hc
  have hex : ∀ n : ℕ, ∃ V : Set (Set X),
      (∀ v ∈ V, IsOpen v) ∧
      (∀ x : X, ∃ v ∈ V, x ∈ v) ∧
      (∀ v ∈ V, ∃ u ∈ insert (F (n+1))ᶜ U, v ⊆ u) ∧
      (∀ x : X, {v | v ∈ V ∧ x ∈ v}.Finite) := by
    intro n
    have hcov : ∀ x ∈ (univ : Set X), ∃ u ∈ insert (F (n+1))ᶜ U, x ∈ u := by
      intro x _
      by_cases hx : x ∈ A
      · obtain ⟨u, hu, hxu⟩ := hc x hx
        exact ⟨u, mem_insert_of_mem _ hu, hxu⟩
      · -- Outside A may belong to a closed layer if layers were not
        -- assumed contained in A; the theorem uses that containment below.
        by_cases h : x ∈ F (n+1)
        · exact False.elim (hx (hFA (n+1) h))
        · exact ⟨(F (n+1))ᶜ, mem_insert _ _, h⟩
    obtain ⟨V,hvo,hvc,hvr,hvf⟩ :=
      hB (insert (F (n+1))ᶜ U)
        (by intro u hu; rcases mem_insert_iff.mp hu with he | he
            · rw [he]; exact (hF _).isOpen_compl
            · exact ho u he) hcov
    exact ⟨V,hvo,fun x => hvc x (mem_univ _),hvr,fun x => hvf x (mem_univ _)⟩
  choose V hvO hvC hvR hvFin using hex
  let W : ℕ → Set (Set X) := fun n =>
    {w | ∃ v ∈ V n, (∃ u ∈ U, v ⊆ u) ∧ w = v \ F n}
  refine ⟨⋃ n, W n, ?_, ?_, ?_, ?_⟩
  · intro w hw
    obtain ⟨n, hn⟩ := mem_iUnion.mp hw
    obtain ⟨v,hv,_,rfl⟩ := hn
    exact (hvO n v hv).sdiff (hF n)
  · intro x hx
    obtain ⟨n, hxn, hxnot⟩ := hfirst x hx
    obtain ⟨v,hv,hxv⟩ := hvC n x
    obtain ⟨u,hu,hsub⟩ := hvR n v hv
    have huU : u ∈ U := by
      rcases mem_insert_iff.mp hu with he | he
      · rw [he] at hsub
        exact False.elim (hsub hxv hxn)
      · exact he
    exact ⟨v \ F n, mem_iUnion.mpr ⟨n, v,hv,⟨u,huU,hsub⟩,rfl⟩, hxv,hxnot⟩
  · intro w hw
    obtain ⟨n,hn⟩ := mem_iUnion.mp hw
    obtain ⟨v,_,⟨u,hu,hsub⟩,rfl⟩ := hn
    exact ⟨u,hu,fun x hx => hsub hx.1⟩
  · intro x hx
    obtain ⟨n,hxn,_⟩ := hfirst x hx
    have hfin : ∀ j : ℕ, {w | w ∈ W j ∧ x ∈ w}.Finite := by
      intro j
      apply ((hvFin j x).image (fun v => v \ F j)).subset
      intro w hw
      obtain ⟨v,hv,_,he⟩ := hw.1
      have hmem : x ∈ v \ F j := he ▸ hw.2
      exact ⟨v,⟨hv,hmem.1⟩,he.symm⟩
    apply ((Finset.range (n+1)).finite_toSet.biUnion
      (fun j _ => hfin j)).subset
    intro w hw
    obtain ⟨j,hj⟩ := mem_iUnion.mp hw.1
    have hj' := hj
    obtain ⟨v,_,_,he⟩ := hj'
    have hnot : x ∉ F j := (he ▸ hw.2).2
    have hlt : j < n+1 := by
      by_contra hn
      exact hnot (hm (Nat.le_of_not_gt hn) hxn)
    exact mem_iUnion₂.mpr ⟨j,Finset.mem_range.mpr hlt,hj,hw.2⟩

#print axioms recover_Fsigma
end FsigmaRecovery
