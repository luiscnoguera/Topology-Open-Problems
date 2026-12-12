import P82P83NetworkCompression

open Set Filter Topology
namespace FanArmRecovery
universe u v
variable {X : Type u} [TopologicalSpace X] {I : Type v}

/-- A compact set in a region with a k-network meets only finitely many
arms when each network member in that region meets finitely many arms. -/
theorem compact_meets_finitely_many_arms (P : Set (Set X)) (hP : NetworkCompression.KNetwork P)
    (U : Set X) (ho : IsOpen U) (arm : I → Set X)
    (hs : ∀ A ∈ P, A ⊆ U → {i | (arm i ∩ A).Nonempty}.Finite)
    (K : Set X) (hk : IsCompact K) (hKU : K ⊆ U) :
    {i | (arm i ∩ K).Nonempty}.Finite := by
  obtain ⟨F,hFP,hK⟩ := hP K hk U ho hKU
  have hfin : (⋃ A ∈ (F : Set (Set X)), {i | (arm i ∩ A).Nonempty}).Finite :=
    F.finite_toSet.biUnion fun A hA => hs A (hFP A hA).1 (hFP A hA).2
  apply hfin.subset
  rintro i ⟨x,hxi,hxK⟩
  obtain ⟨A,hAx⟩ := mem_iUnion.mp (hK hxK)
  obtain ⟨hAF,hxA⟩ := mem_iUnion.mp hAx
  exact mem_iUnion.mpr ⟨A,mem_iUnion.mpr ⟨hAF,⟨x,hxi,hxA⟩⟩⟩

/-- For a subset of a one-apex family, closures are detected on the
one-arm compact pieces if every compact set in a closed carrier meets
only finitely many arms. This recovers the closed-set topology of a fan. -/
theorem closed_of_armwise_closed [SequentialSpace X] [T1Space X]
    (p : X) (C : Set X) (hC : IsClosed C) (arm : I → Set X)
    (hfinite : ∀ K : Set X, IsCompact K → K ⊆ C → {i | (arm i ∩ K).Nonempty}.Finite)
    (A : Set X) (hAC : A ⊆ C) (hA : A ⊆ insert p (⋃ i, arm i))
    (hArm : ∀ i, IsClosed (A ∩ insert p (arm i))) : IsClosed A := by
  apply IsSeqClosed.isClosed
  intro g x hg hconv
  let K : Set X := insert x (range g)
  have hxC : x ∈ C := hC.mem_of_tendsto hconv (Eventually.of_forall fun n => hAC (hg n))
  have hKC : K ⊆ C := insert_subset_iff.mpr ⟨hxC,range_subset_iff.mpr fun n => hAC (hg n)⟩
  let L := hfinite K hconv.isCompact_insert_range hKC
  let D : Set X := (A ∩ {p}) ∪ ⋃ i ∈ L.toFinset, (A ∩ insert p (arm i))
  have hD : IsClosed D := by
    apply IsClosed.union
    · by_cases hp : p ∈ A
      · have hEq : A ∩ {p} = ({p} : Set X) := inter_eq_right.mpr (singleton_subset_iff.mpr hp)
        rw [hEq]
        exact isClosed_singleton
      · have hEq : A ∩ {p} = (∅ : Set X) := by
          ext y
          simp only [mem_empty_iff_false, iff_false]
          rintro ⟨hy,hyp⟩
          have he : y = p := mem_singleton_iff.mp hyp
          exact hp (he ▸ hy)
        rw [hEq]
        exact isClosed_empty
    · exact L.toFinset.finite_toSet.isClosed_biUnion (fun i _ => hArm i)
  have hDsub : D ⊆ A := by
    rintro y (hy | hy)
    · exact hy.1
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hy
      obtain ⟨_,hy'⟩ := mem_iUnion.mp hi
      exact hy'.1
  apply hDsub
  apply hD.mem_of_tendsto hconv
  apply Eventually.of_forall
  intro n
  rcases mem_insert_iff.mp (hA (hg n)) with hn | hn
  · exact Or.inl ⟨hg n,mem_singleton_iff.mpr hn⟩
  · obtain ⟨i,hi⟩ := mem_iUnion.mp hn
    have hiL : i ∈ L.toFinset := L.mem_toFinset.mpr ⟨g n,hi,mem_insert_of_mem _ ⟨n,rfl⟩⟩
    exact Or.inr (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨hiL,hg n,mem_insert_of_mem _ hi⟩⟩)

#print axioms compact_meets_finitely_many_arms
#print axioms closed_of_armwise_closed
end FanArmRecovery
