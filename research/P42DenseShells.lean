import Mathlib

namespace P42DenseShells
open Set Filter Topology
universe u
variable {X : Type u} [TopologicalSpace X]

def Star (U : Set (Set X)) (T : Set X) : Set X :=
  {x | ∃ C ∈ U, x ∈ C ∧ (C ∩ T).Nonempty}

theorem closure_into_star (U : Set (Set X))
    (ho : ∀ C ∈ U, IsOpen C) (hc : ∀ x : X, ∃ C ∈ U, x ∈ C)
    (T : Set X) : closure T ⊆ Star U T := by
  intro x hx
  obtain ⟨C,hCU,hxC⟩ := hc x
  have hT := (mem_closure_iff_nhds.mp hx) C ((ho C hCU).mem_nhds hxC)
  obtain ⟨y,hyC,hyT⟩ := hT
  exact ⟨C,hCU,hxC,y,hyC,hyT⟩

/-- If first stars cover a dense set, their second stars cover the space. -/
theorem dense_to_double (U : Set (Set X))
    (ho : ∀ C ∈ U, IsOpen C) (hc : ∀ x : X, ∃ C ∈ U, x ∈ C)
    {D S : Set X} (hd : Dense D) (hDS : D ⊆ ⋃ p ∈ S, Star U {p}) :
    (⋃ p ∈ S, Star U (Star U {p})) = univ := by
  apply eq_univ_of_forall
  intro x
  obtain ⟨C,hCU,hxC⟩ := hc x
  have hx : x ∈ closure D := hd x
  obtain ⟨d,hdC,hdD⟩ := (mem_closure_iff_nhds.mp hx) C ((ho C hCU).mem_nhds hxC)
  obtain ⟨p,hp⟩ := mem_iUnion.mp (hDS hdD)
  obtain ⟨hpS,hdp⟩ := mem_iUnion.mp hp
  exact mem_iUnion.mpr ⟨p,mem_iUnion.mpr ⟨hpS,C,hCU,hxC,d,hdC,hdp⟩⟩

/-- A separated set of isolated nodes yields a genuinely locally finite
family, not just point-finite incidence with the cover. -/
theorem separated_singletons (U : Set (Set X)) (ho : ∀ C ∈ U, IsOpen C)
    (hc : ∀ x : X, ∃ C ∈ U, x ∈ C) {S : Set X}
    (hs : ∀ C ∈ U, ∀ x ∈ S ∩ C, ∀ y ∈ S ∩ C, x = y) :
    LocallyFinite (fun s : S => ({s.val} : Set X)) := by
  classical
  intro x
  obtain ⟨C,hCU,hxC⟩ := hc x
  refine ⟨C,(ho C hCU).mem_nhds hxC,?_⟩
  apply Set.Subsingleton.finite
  intro i hi j hj
  obtain ⟨a,hai,haC⟩ := hi
  obtain ⟨b,hbj,hbC⟩ := hj
  have hia : a = i.val := mem_singleton_iff.mp hai
  have hjb : b = j.val := mem_singleton_iff.mp hbj
  apply Subtype.ext
  exact hs C hCU i.val ⟨i.property,hia ▸ haC⟩ j.val ⟨j.property,hjb ▸ hbC⟩

def Shell (A B : ℕ → Set X) (G : Set X) (n : ℕ) : Set X :=
  (B n ∩ G) \ (⋃ k ∈ Iio n, closure (A k))

/-- Shells can be supported on a selected open part of a closed region.
Local finiteness is controlled by the inner layers on that whole region. -/
theorem shells_on_closed_region (A B : ℕ → Set X) {H G : Set X}
    (hH : IsClosed H) (hG : IsOpen G) (hGH : G ⊆ H)
    (hA : ∀ n, IsOpen (A n)) (hB : ∀ n, IsOpen (B n))
    (hcover : H ⊆ ⋃ n, A n) (hBuffer : ∀ n, closure (A n) ⊆ B n) :
    (∀ n, IsOpen (Shell A B G n)) ∧
    (⋃ n, Shell A B G n) = G ∧ LocallyFinite (Shell A B G) := by
  classical
  refine ⟨?_,?_,?_⟩
  · intro n
    have hclosed : IsClosed (⋃ k ∈ Iio n, closure (A k)) :=
      (finite_Iio n).isClosed_biUnion (fun _ _ => isClosed_closure)
    exact ((hB n).inter hG).inter hclosed.isOpen_compl
  · apply Subset.antisymm
    · intro x hx
      obtain ⟨n,hn⟩ := mem_iUnion.mp hx
      exact hn.1.2
    · intro x hxG
      have he : ∃ n, x ∈ closure (A n) := by
        obtain ⟨n,hn⟩ := mem_iUnion.mp (hcover (hGH hxG))
        exact ⟨n,subset_closure hn⟩
      let n := Nat.find he
      have hn := Nat.find_spec he
      refine mem_iUnion.mpr ⟨n,⟨hBuffer n hn,hxG⟩,?_⟩
      intro hx
      obtain ⟨k,hk⟩ := mem_iUnion.mp hx
      obtain ⟨hkn,hkcl⟩ := mem_iUnion.mp hk
      exact Nat.find_min he hkn hkcl
  · intro x
    by_cases hx : x ∈ H
    · obtain ⟨k,hk⟩ := mem_iUnion.mp (hcover hx)
      refine ⟨A k,(hA k).mem_nhds hk,(finite_Iic k).subset ?_⟩
      rintro n ⟨y,hy,hyA⟩
      change n ≤ k
      exact le_of_not_gt (fun hkn : k < n => hy.2
        (mem_iUnion.mpr ⟨k,mem_iUnion.mpr ⟨hkn,subset_closure hyA⟩⟩))
    · refine ⟨Hᶜ,hH.isOpen_compl.mem_nhds hx,finite_empty.subset ?_⟩
      rintro n ⟨y,hy,hyH⟩
      exact (hyH (hGH hy.1.2)).elim

#print axioms closure_into_star
#print axioms dense_to_double
#print axioms separated_singletons
#print axioms shells_on_closed_region
end P42DenseShells
