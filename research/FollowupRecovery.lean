import FiberRecovery
import IsolatedLiftRecovery
import Mathlib

open Set Filter Topology
namespace FollowupRecovery

/-- Countable paracompact rank layers separate any countable subfamily of
an almost-disjoint family from its complement, including cofinite tails.
No countable-incidence assumption is imposed on the other arms. -/
theorem countable_arm_separator {J : Type*} (A : J → Set ℕ) (b : ℕ → J)
    (E : ℕ → Set ℕ) (hmono : Antitone E)
    (had : ∀ i j, i ≠ j → (A i ∩ A j).Finite)
    (hcontains : ∀ n, (A (b n) \ E n).Finite)
    (havoid : ∀ j, ∃ m, (A j ∩ E m).Finite) :
    ∃ S : Set ℕ, (∀ n, (A (b n) \ S).Finite) ∧
      ∀ j ∉ range b, (A j ∩ S).Finite := by
  classical
  let S := ⋃ n, A (b n) ∩ E n
  refine ⟨S,?_,?_⟩
  · intro n
    apply (hcontains n).subset
    rintro x ⟨hx,hnot⟩
    exact ⟨hx,fun he => hnot (mem_iUnion.mpr ⟨n,hx,he⟩)⟩
  · intro j hj
    obtain ⟨m,hm⟩ := havoid j
    have hsmall : (⋃ n ∈ (↑(Finset.range m) : Set ℕ), A j ∩ A (b n)).Finite :=
      (Finset.range m).finite_toSet.biUnion (fun n _ => had j (b n) (by
        intro he; exact hj ⟨n,he.symm⟩))
    apply (hsmall.union hm).subset
    rintro x ⟨hx,hS⟩
    obtain ⟨n,hn⟩ := mem_iUnion.mp hS
    by_cases h : n < m
    · exact Or.inl (mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨Finset.mem_range.mpr h,hx,hn.1⟩⟩)
    · exact Or.inr ⟨hx,hmono (Nat.le_of_not_gt h) hn.2⟩

/-- Local sequence-lift recovery: the isolated-fiber hypothesis is not
needed to obtain a lift limit in any chosen closed neighborhood of a point
in the fiber. Closedness of the map is also unnecessary. -/
theorem localized_fiber_lift {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] (B : WeakBaseTransfer.CountableWeakBase X) (f : X → Y)
    (hf : Continuous f) (hop : IsOpenMap f) (x : X) (C : Set X)
    (hc : IsClosed C) (hx : x ∈ interior C)
    (g : ℕ → Y) (hg : Tendsto g atTop (𝓝 (f x))) :
    ∃ z ∈ C, f z = f x ∧ ∃ h : ℕ → X,
      Tendsto h atTop (𝓝 z) ∧ ∀ n, ∃ m, f (h n) = g m := by
  classical
  by_cases he : f x ∈ range g
  · obtain ⟨m,hm⟩ := he
    exact ⟨x,interior_subset hx,rfl,fun _ => x,tendsto_const_nhds,fun _ => ⟨m,hm.symm⟩⟩
  let A := C ∩ f ⁻¹' range g
  have hcl : x ∈ closure A := by
    rw [mem_closure_iff]
    intro U hU hxU
    have hopen : IsOpen (f '' (U ∩ interior C)) := hop _ (hU.inter isOpen_interior)
    have hmem : f x ∈ f '' (U ∩ interior C) := ⟨x,⟨hxU,hx⟩,rfl⟩
    obtain ⟨N,hN⟩ := eventually_atTop.mp (tendsto_nhds.mp hg _ hopen hmem)
    obtain ⟨z,hz,hfz⟩ := hN N le_rfl
    exact ⟨z,hz.1,interior_subset hz.2,N,hfz.symm⟩
  have hn : ¬ IsClosed A := fun h => he ((h.closure_eq ▸ hcl).2)
  obtain ⟨z,hz,h,hh,hlim⟩ := IsolatedLiftRecovery.nonclosed_sequence B A hn
  have hzC : z ∈ C := hc.mem_of_tendsto hlim (Eventually.of_forall fun n => (hh n).1)
  have hr : IsClosed (insert (f x) (range g)) := hg.isCompact_insert_range.isClosed
  have hzy : f z ∈ insert (f x) (range g) := hr.mem_of_tendsto
    (hf.continuousAt.tendsto.comp hlim) (Eventually.of_forall fun n => Or.inr (hh n).2)
  have heq : f z = f x := by
    rcases hzy with hzy|hzy
    · exact hzy
    · exact False.elim (hz ⟨hzC,hzy⟩)
  refine ⟨z,hzC,heq,h,hlim,?_⟩
  intro n
  obtain ⟨m,hm⟩ := (hh n).2
  exact ⟨m,hm.symm⟩

section Product
variable {X K I : Type*} [TopologicalSpace X] [TopologicalSpace K]
open FiberRecovery

/-- Dense product subsets supply all vertical tests over an isolated point,
not merely a dense projection. -/
theorem dense_isolated_slice (D : Set (X × K)) (hD : Dense D)
    (x : X) (hx : IsOpen ({x} : Set X)) (V : Set K)
    (hV : IsOpen V) (hn : V.Nonempty) :
    ∃ k ∈ V, (x,k) ∈ D := by
  obtain ⟨k,hk⟩ := hn
  obtain ⟨⟨a,b⟩,hab,hd⟩ := dense_iff_inter_open.mp hD (({x} : Set X) ×ˢ V)
    (hx.prod hV) ⟨(x,k),rfl,hk⟩
  have he : a = x := hab.1
  subst a
  exact ⟨b,hab.2,hd⟩

/-- Point-finite horizontal incidence supplies a finite vertical budget at
every selected isolated point. The recovered set is closed discrete in
the actual product, and every original cover member hit is an actual hit
of the arbitrary dense set D. -/
theorem product_selector_recovery [T1Space K] (D : Set (X × K)) (hD : Dense D)
    (P : I → Set X) (L : I → Finset (Set K)) (U : Set (Set (X × K)))
    (E : Set X) (hE : HereditaryClosed E)
    (hiso : ∀ a ∈ E, IsOpen ({a} : Set X))
    (hpoint : ∀ a, {i | a ∈ P i}.Finite)
    (hstar : ∀ x, ∃ i, x ∈ P i ∧ ∃ a ∈ E, a ∈ P i)
    (hopen : ∀ i V, V ∈ L i → IsOpen V ∧ V.Nonempty)
    (hcover : ∀ i k, ∃ V ∈ L i, k ∈ V)
    (hbox : ∀ i V, V ∈ L i → ∃ W ∈ U, P i ×ˢ V ⊆ W) :
    ∃ S : Set (X × K), S ⊆ D ∧ HereditaryClosed S ∧
      ∀ p : X × K, ∃ W ∈ U, p ∈ W ∧ (W ∩ S).Nonempty := by
  classical
  have hh : ∀ (a : E) (i : I) (V : {V // V ∈ L i}),
      ∃ k ∈ V.1, (a.1,k) ∈ D := fun a i V =>
    dense_isolated_slice D hD a.1 (hiso a.1 a.2) V.1
      (hopen i V.1 V.2).1 (hopen i V.1 V.2).2
  choose pick hpV hpD using hh
  let S : Set (X × K) := {p | ∃ (a : E) (i : I) (V : {V // V ∈ L i}),
    p.1 = a.1 ∧ a.1 ∈ P i ∧ p.2 = pick a i V}
  refine ⟨S,?_,?_,?_⟩
  · rintro ⟨x,k⟩ ⟨a,i,V,hx,_,hk⟩
    change (x,k) ∈ D
    rw [hx,hk]
    exact hpD a i V
  · apply fiber_decomposition_reverse S
    · intro B hB
      apply hE B
      intro x hx
      obtain ⟨p,hp,rfl⟩ := hB hx
      obtain ⟨a,i,V,he,_,_⟩ := hp
      rw [he]
      exact a.2
    · intro x
      by_cases hx : x ∈ E
      · let J := {i : I // x ∈ P i}
        letI : Fintype J := (hpoint x).fintype
        let e : (Σ i : J, {V // V ∈ L i.1}) → K :=
          fun j => pick ⟨x,hx⟩ j.1.1 j.2
        apply (Set.finite_range e).subset
        intro k hk
        obtain ⟨a,i,V,he,hi,hv⟩ := hk
        have ha : a = (⟨x,hx⟩ : E) := Subtype.ext he.symm
        subst a
        exact ⟨⟨⟨i,hi⟩,V⟩,hv.symm⟩
      · have hem : Fiber S x = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro k hk
          obtain ⟨a,i,V,he,_,_⟩ := hk
          exact hx (he.symm ▸ a.2)
        rw [hem]
        exact finite_empty
  · rintro ⟨x,k⟩
    obtain ⟨i,hxi,a,ha,hai⟩ := hstar x
    obtain ⟨V,hV,hk⟩ := hcover i k
    obtain ⟨W,hW,hsub⟩ := hbox i V hV
    let aa : E := ⟨a,ha⟩
    let VV : {V // V ∈ L i} := ⟨V,hV⟩
    exact ⟨W,hW,hsub ⟨hxi,hk⟩,⟨(a,pick aa i VV),hsub ⟨hai,hpV aa i VV⟩,
      aa,i,VV,rfl,hai,rfl⟩⟩
end Product

#print axioms countable_arm_separator
#print axioms localized_fiber_lift
#print axioms dense_isolated_slice
#print axioms product_selector_recovery
end FollowupRecovery
