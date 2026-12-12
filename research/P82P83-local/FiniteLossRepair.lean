import Mathlib

open Set Topology
namespace FiniteLossRepair
universe u v
variable {X : Type u} [TopologicalSpace X] {J : Type v}

/-- The closed set that matters is determined by the finitely many labels
selected for the current compact test. The global union need not be closed. -/
def loss (C T : J → Set X) (j : J) : Set X :=
  closure (C j \ T j)

theorem isCompact_test_loss (K : Set X) (hK : IsCompact K)
    (F : Finset J) (C T : J → Set X) :
    IsCompact (K ∩ ⋃ j ∈ F, loss C T j) := by
  exact hK.inter_right (isClosed_biUnion_finset (fun _ _ => isClosed_closure))

theorem compact_loss_inside_global (K : Set X) (F : Finset J) (C T : J → Set X) :
    (K ∩ ⋃ j ∈ F, loss C T j) ⊆ ⋃ j, loss C T j := by
  intro x hx
  obtain ⟨j,_,hj⟩ := mem_iUnion₂.mp hx.2
  exact mem_iUnion.mpr ⟨j,hj⟩

/-- A single closed residual suffices after the finite loss set is
protected. Unlike a global exceptional envelope, this loss set depends
on the compact test's selected packet. -/
theorem recover_closed_pieces (K : Set X) (F : Finset J)
    (C T : J → Set X) (V : Set X) (hV : IsOpen V)
    (hC : ∀ j ∈ F, IsClosed (C j))
    (hCov : K ⊆ ⋃ j ∈ F, C j)
    (hLoss : K ∩ ⋃ j ∈ F, loss C T j ⊆ V) :
    ∃ R : Set X, IsClosed R ∧
      (∀ j ∈ F, IsClosed (R ∩ C j) ∧ K ∩ (R ∩ C j) ⊆ T j) ∧
      K ⊆ V ∪ ⋃ j ∈ F, (R ∩ C j) := by
  let R := Vᶜ
  have hR : IsClosed R := hV.isClosed_compl
  refine ⟨R,hR,fun j hj => ⟨hR.inter (hC j hj),?_⟩,?_⟩
  · rintro x ⟨hxK,hxR,hxC⟩
    by_contra hxT
    have h : x ∈ loss C T j := subset_closure ⟨hxC,hxT⟩
    exact hxR (hLoss ⟨hxK,mem_iUnion₂.mpr ⟨j,hj,h⟩⟩)
  · intro x hx
    by_cases hxV : x ∈ V
    · exact Or.inl hxV
    · obtain ⟨j,hj,hxj⟩ := mem_iUnion₂.mp (hCov hx)
      exact Or.inr (mem_iUnion₂.mpr ⟨j,hj,hxV,hxj⟩)

/-- Finite repairs can be gathered after choosing the packet. Each local
repair only needs to supply an open test neighborhood at one loss point. -/
theorem finite_loss_neighborhoods {I : Type v}
    (K : Set X) (hK : IsCompact K) (F : Finset J) (C T : J → Set X)
    (V : I → Set X) (hV : ∀ i, IsOpen (V i))
    (hCov : K ∩ ⋃ j ∈ F, loss C T j ⊆ ⋃ i, V i) :
    ∃ G : Finset I, K ∩ ⋃ j ∈ F, loss C T j ⊆ ⋃ i ∈ G, V i :=
  (isCompact_test_loss K hK F C T).elim_finite_subcover V hV hCov

#print axioms isCompact_test_loss
#print axioms compact_loss_inside_global
#print axioms recover_closed_pieces
#print axioms finite_loss_neighborhoods
end FiniteLossRepair
