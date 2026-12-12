import NetworkRecovery
import Mathlib

namespace PuncturedHCPRecovery
open Set Filter Topology NetworkRecovery
universe u v
variable {X : Type u} [TopologicalSpace X] {I : Type v}

def HCP (A : I → Set X) : Prop :=
  ∀ B : I → Set X, (∀ i, B i ⊆ A i) → IsClosed (⋃ i, closure (B i))

/-- Closing the actual members preserves HCP, by local closed separation
at a point outside all the submember closures. -/
theorem hcp_closures [RegularSpace X] (A : I → Set X) (hA : HCP A) :
    HCP (fun i => closure (A i)) := by
  classical
  intro B hB
  apply isClosed_of_closure_subset
  intro x hx
  by_contra hn
  have hxB : ∀ i, x ∉ closure (B i) := fun i hi =>
    hn (mem_iUnion.mpr ⟨i,hi⟩)
  have hF : ∀ i, ∃ F : Set X, F ∈ 𝓝 x ∧ IsClosed F ∧ F ⊆ (closure (B i))ᶜ :=
    fun i => exists_mem_nhds_isClosed_subset (isClosed_closure.isOpen_compl.mem_nhds (hxB i))
  choose F hFn hFc hFs using hF
  let C (i : I) : Set X := A i \ F i
  have hC := hA C (fun _ => diff_subset)
  have hsub : ∀ i, B i ⊆ closure (C i) := by
    intro i z hz
    rw [mem_closure_iff]
    intro V hV hzV
    have hzF : z ∈ (F i)ᶜ := fun h => (hFs i h) (subset_closure hz)
    obtain ⟨a,ha,haA⟩ := mem_closure_iff.mp (hB i hz)
      (V ∩ (F i)ᶜ) (hV.inter (hFc i).isOpen_compl) ⟨hzV,hzF⟩
    exact ⟨a,ha.1,haA,ha.2⟩
  have hBC : (⋃ i, closure (B i)) ⊆ ⋃ i, closure (C i) := by
    intro z hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    exact mem_iUnion.mpr ⟨i,closure_minimal (hsub i) isClosed_closure hi⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp (closure_minimal hBC hC hx)
  have hxint : x ∈ interior (F i) := mem_interior_iff_mem_nhds.mpr (hFn i)
  have havoid : C i ⊆ (interior (F i))ᶜ :=
    fun z hz hzi => hz.2 (interior_subset hzi)
  exact (closure_minimal havoid isOpen_interior.isClosed_compl hi) hxint

def High (A : I → Set X) : Set X := {x | ¬ {i : I | x ∈ A i}.Finite}

/-- The previously proved finite matching criterion, expressed as a finite
vertex cover of the actual compact incidence graph. -/
def CompactIncidence (A : I → Set X) : Prop :=
  ∀ K : Set X, IsCompact K →
    ∃ E : Finset I, ∃ P : Finset X,
      ∀ x ∈ K, ∀ i, x ∈ A i → i ∈ E ∨ x ∈ P

theorem high_finite_on_compact (A : I → Set X) (hA : CompactIncidence A)
    (K : Set X) (hK : IsCompact K) : (K ∩ High A).Finite := by
  classical
  obtain ⟨E,P,h⟩ := hA K hK
  apply P.finite_toSet.subset
  intro x hx
  by_contra hn
  exact hx.2 (E.finite_toSet.subset fun i hi => (h x hx.1 i hi).resolve_right hn)

theorem high_hereditary_closed [T1Space X] (A : I → Set X)
    (hA : CompactIncidence A) (hk : KClosedTest X)
    (S : Set X) (hS : S ⊆ High A) : IsClosed S := by
  apply hk
  intro K hK
  have hf : (S ∩ K).Finite :=
    (high_finite_on_compact A hA K hK).subset fun _ hx => ⟨hx.2,hS hx.1⟩
  refine ⟨S ∩ K,hf.isClosed,?_⟩
  ext x
  simp [and_assoc]

/-- Removing exactly the infinite-incidence points recovers compact-finite
layers. Every omitted point is in the separately compact-finite singleton
family of High A, so finite compact coverage can be restored in writing. -/
theorem puncture_compact_finite (A : I → Set X) (hA : CompactIncidence A) :
    CompactFinite (fun i => A i \ High A) := by
  classical
  intro K hK
  obtain ⟨E,P,h⟩ := hA K hK
  let Q : Set X := (↑P : Set X) \ High A
  have hQ : Q.Finite := P.finite_toSet.subset diff_subset
  have hfin : ∀ x ∈ Q, {i : I | x ∈ A i}.Finite := by
    intro x hx
    exact Classical.byContradiction hx.2
  apply (E.finite_toSet.union (hQ.biUnion hfin)).subset
  intro i hi
  obtain ⟨x,hxK,hxA,hxD⟩ := hi
  rcases h x hxK i hxA with hE|hP
  · exact Or.inl hE
  · exact Or.inr (mem_iUnion₂.mpr ⟨x,⟨hP,hxD⟩,hxA⟩)

#print axioms hcp_closures
#print axioms high_finite_on_compact
#print axioms high_hereditary_closed
#print axioms puncture_compact_finite
end PuncturedHCPRecovery
