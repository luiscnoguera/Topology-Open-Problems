import RelationalCertificates

open Set FunctionCertificates
namespace DissonantProjection
universe u
variable {X K D : Type u}

/-- An open continuous surjection from a consonant space to a compact T1
space admits an exact compact lift of the full target. -/
theorem liftFull [TopologicalSpace X] [TopologicalSpace K] [CompactSpace K] [T1Space K]
    (π : X → K) (hπ : Continuous π) (hop : IsOpenMap π) (hs : Function.Surjective π)
    (hc : Consonant X) : ∃ A : Set X, IsCompact A ∧ π '' A = univ := by
  classical
  let H : Set (Set X) := {U | IsOpen U ∧ ∀ k, ∃ x ∈ U, π x = k}
  have hh : CompactFamily H := by
    refine ⟨fun _ h => h.1, ?_, ?_⟩
    · intro U hu V hv h
      refine ⟨hv,fun k => ?_⟩
      obtain ⟨x,hx,he⟩ := hu.2 k
      exact ⟨x,h hx,he⟩
    intro C hC h
    have hcov : (univ : Set K) ⊆ ⋃ U : C, π '' U.val := by
      intro k _
      obtain ⟨x,hx,he⟩ := h.2 k
      obtain ⟨U,hu,hxu⟩ := mem_sUnion.mp hx
      exact mem_iUnion.mpr ⟨⟨U,hu⟩,x,hxu,he⟩
    obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover
      (fun U : C => π '' U.val) (fun U => hop _ (hC _ U.property)) hcov
    have hsub (U : Set X) (hu : U ∈ t.image Subtype.val) : U ∈ C := by
      obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hu
      exact s.property
    refine ⟨t.image Subtype.val,hsub,isOpen_sUnion (fun U hu => hC U (hsub U hu)),fun k => ?_⟩
    obtain ⟨U,hU,hk⟩ := mem_iUnion₂.mp (ht (mem_univ k))
    obtain ⟨x,hx,he⟩ := hk
    exact ⟨x,mem_sUnion.mpr ⟨U.val,Finset.mem_image_of_mem _ hU,hx⟩,he⟩
  have hall : univ ∈ H := by
    refine ⟨isOpen_univ,fun k => ?_⟩
    obtain ⟨x,hx⟩ := hs k
    exact ⟨x,trivial,hx⟩
  obtain ⟨A,ha,_,hgen⟩ := hc H hh univ hall
  refine ⟨A,ha,eq_univ_of_forall fun k => ?_⟩
  by_contra hn
  have hsub : A ⊆ π ⁻¹' ({k}ᶜ : Set K) :=
    fun x hx he => hn ⟨x,hx,he⟩
  obtain ⟨x,hx,he⟩ := (hgen _ (isClosed_singleton.isOpen_compl.preimage hπ) hsub).2 k
  exact hx he

theorem finiteCompact [TopologicalSpace X]
    (ho : ∀ B : Set X, B.Countable → IsOpen Bᶜ)
    (A : Set X) (ha : IsCompact A) : A.Finite := by
  classical
  by_contra h
  let e := Set.Infinite.natEmbedding A h
  let b : ℕ → X := fun n => (e n).val
  have hi : Function.Injective b := fun i j he => e.injective (Subtype.ext he)
  let U (n : ℕ) := (range b \ {b n})ᶜ
  have hu (n : ℕ) : IsOpen (U n) := ho _ ((countable_range b).mono (fun _ h => h.1))
  have hc : A ⊆ ⋃ n, U n := by
    intro x _
    by_cases hx : x ∈ range b
    · obtain ⟨n,rfl⟩ := hx
      exact mem_iUnion.mpr ⟨n,fun h' => h'.2 rfl⟩
    · exact mem_iUnion.mpr ⟨0,fun h' => hx h'.1⟩
  obtain ⟨t,ht⟩ := ha.elim_finite_subcover U hu hc
  obtain ⟨n,hn⟩ := (Set.infinite_univ.diff t.finite_toSet).nonempty
  obtain ⟨m,hm,hb⟩ := mem_iUnion₂.mp (ht (e n).property)
  exact hb ⟨mem_range_self n,fun he => hn.2 ((hi (show b n = b m from he)).symm ▸ hm)⟩

variable [TopologicalSpace K]

def thick (K D : Type u) [TopologicalSpace K] : TopologicalSpace (K × D) where
  IsOpen U := ∀ x ∈ U, ∃ V : Set K, IsOpen V ∧ x.1 ∈ V ∧
    ∃ B : Set D, B.Countable ∧ V ×ˢ Bᶜ ⊆ U
  isOpen_univ := fun _ _ => ⟨univ,isOpen_univ,trivial,∅,countable_empty,subset_univ _⟩
  isOpen_inter U V hU hV x h := by
    obtain ⟨S,hS,hs,A,ha,h1⟩ := hU x h.1
    obtain ⟨T,hT,ht,B,hb,h2⟩ := hV x h.2
    refine ⟨S ∩ T,hS.inter hT,⟨hs,ht⟩,A ∪ B,ha.union hb,?_⟩
    exact fun y hy => ⟨h1 ⟨hy.1.1,fun e => hy.2 (Or.inl e)⟩,
      h2 ⟨hy.1.2,fun e => hy.2 (Or.inr e)⟩⟩
  isOpen_sUnion C h x hx := by
    obtain ⟨U,hu,hxu⟩ := mem_sUnion.mp hx
    obtain ⟨S,hS,hs,A,ha,h1⟩ := h U hu x hxu
    exact ⟨S,hS,hs,A,ha,h1.trans (subset_sUnion_of_mem hu)⟩

theorem smallExclusions {A B : Type*} {C : Set A} (p : A → B) (hc : C.Countable) :
    (p '' C).Countable := by
  exact Set.Countable.image hc p

theorem dissonant (K D : Type u) [TopologicalSpace K] [CompactSpace K] [T1Space K]
    [Infinite K] [Uncountable D] : ¬ @Consonant (K × D) (thick K D) := by
  letI := thick K D
  have hp : Continuous (Prod.fst : K × D → K) := by
    apply continuous_def.mpr
    intro U hu x hx
    exact ⟨U,hu,hx,∅,countable_empty,fun _ h => h.1⟩
  have hop : IsOpenMap (Prod.fst : K × D → K) := by
    intro U hu
    apply isOpen_iff_forall_mem_open.mpr
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨V,hv,hxv,B,hb,h⟩ := hu x hx
    obtain ⟨d,hd⟩ : Bᶜ.Nonempty := by
      by_contra! hn
      exact not_countable_univ (hb.mono fun d _ => by
        by_contra hd
        exact (show d ∈ (∅ : Set D) from hn ▸ (show d ∈ Bᶜ from hd)).elim)
    exact ⟨V,fun k hk => ⟨(k,d),h ⟨hk,hd⟩,rfl⟩,hv,hxv⟩
  have ho : ∀ B : Set (K × D), B.Countable → IsOpen Bᶜ := by
    intro B hb x _
    exact ⟨univ,isOpen_univ,trivial,Prod.snd '' B,smallExclusions _ hb,
      fun y hy he => hy.2 ⟨y,he,rfl⟩⟩
  intro hc
  obtain ⟨A,ha,he⟩ := liftFull Prod.fst hp hop
    (fun k => ⟨(k,Classical.arbitrary D),rfl⟩) hc
  exact Set.infinite_univ (he ▸ (finiteCompact ho A ha).image Prod.fst)
end DissonantProjection

namespace DissonantProjection
open Set FunctionCertificates
universe u
theorem missingFiber {X K : Type*} [TopologicalSpace K] [T1Space K]
    {A : Set X} (π : X → K) (ha : A.Finite) :
    IsOpen (π '' A)ᶜ := by
  exact (ha.image π).isClosed.isOpen_compl

theorem witness : ∃ (X : Type u) (_ : TopologicalSpace X), ¬ Consonant X := by
  let K := ULift.{u} (ℕ → Bool)
  let D := ULift.{u} ℝ
  exact ⟨K × D, thick K D, dissonant K D⟩
end DissonantProjection
