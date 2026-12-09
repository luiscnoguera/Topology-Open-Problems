import Mathlib

/-! P20: a countable rectangular off-diagonal cover and a countable
compact cover give a countable network. A convex open basis turns
such a network into a countable base. -/
namespace RectangularNetwork
open Set Topology
set_option autoImplicit false
set_option warningAsError true
universe u v
variable {X : Type u} [TopologicalSpace X]

def Network {I : Type v} (N : I → Set X) : Prop :=
  ∀ x : X, ∀ U : Set X, IsOpen U → x ∈ U →
    ∃ i, x ∈ N i ∧ N i ⊆ U

def RectCover (U V : ℕ → Set X) : Prop :=
  (∀ n, IsOpen (U n)) ∧ (∀ n, IsOpen (V n)) ∧
  (∀ n, Disjoint (U n) (V n)) ∧
  ∀ x y : X, x ≠ y → ∃ n, x ∈ U n ∧ y ∈ V n

def compactNetwork (K U : ℕ → Set X) (i : ℕ × Finset ℕ) : Set X :=
  {x | x ∈ K i.1 ∧ ∀ n ∈ i.2, x ∈ U n}

theorem compact_network (K U V : ℕ → Set X) (hk : ∀ k, IsCompact (K k))
    (hcov : ∀ x : X, ∃ k, x ∈ K k) (hrect : RectCover U V) :
    Network (compactNetwork K U) := by
  classical
  obtain ⟨_,ho,hd,hr⟩ := hrect
  intro x O hO hx
  obtain ⟨k,hxK⟩ := hcov x
  let J := {n : ℕ // x ∈ U n}
  have hcover : K k \ O ⊆ ⋃ j : J, V j.val := by
    intro y hy
    have hne : x ≠ y := fun he => hy.2 (he ▸ hx)
    obtain ⟨n,hxn,hyn⟩ := hr x y hne
    exact mem_iUnion.mpr ⟨⟨n,hxn⟩,hyn⟩
  obtain ⟨F,hF⟩ := ((hk k).diff hO).elim_finite_subcover
    (fun j : J => V j.val) (fun j => ho j.val) hcover
  let G : Finset ℕ := F.image Subtype.val
  refine ⟨(k,G),⟨hxK,?_⟩,?_⟩
  · intro n hn
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hn
    exact j.property
  · intro y hy
    by_contra hn
    have hyK : y ∈ K k := hy.1
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hF ⟨hyK,hn⟩)
    obtain ⟨hjF,hyV⟩ := mem_iUnion.mp hj
    have hyU := hy.2 j.val (Finset.mem_image.mpr ⟨j,hjF,rfl⟩)
    exact Set.disjoint_left.mp (hd j.val) hyU hyV

section Ordered
variable [LinearOrder X]

def ConvexBasis : Prop :=
  ∀ x : X, ∀ U : Set X, IsOpen U → x ∈ U →
    ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧
      ∀ a ∈ W, ∀ b ∈ W, ∀ z : X, a ≤ z → z ≤ b → z ∈ W

def hull (S : Set X) : Set X :=
  {x | ∃ a ∈ S, ∃ b ∈ S, a ≤ x ∧ x ≤ b}

theorem left_witness (W : Set X) (x : X) (hx : x ∈ W)
    (ho : ∀ a : X, IsOpen (Ioi a)) :
    ∃ a ∈ W, ∃ L : Set X, IsOpen L ∧ x ∈ L ∧
      ∀ y ∈ W, y ∈ L → a ≤ y := by
  by_cases h : ∃ a ∈ W, a < x
  · obtain ⟨a,ha,hax⟩ := h
    exact ⟨a,ha,Ioi a,ho a,hax,fun y _ hy => (show a < y from hy).le⟩
  · refine ⟨x,hx,univ,isOpen_univ,mem_univ _,?_⟩
    intro y hy _
    exact le_of_not_gt (fun hlt => h ⟨y,hy,hlt⟩)

theorem right_witness (W : Set X) (x : X) (hx : x ∈ W)
    (ho : ∀ a : X, IsOpen (Iio a)) :
    ∃ b ∈ W, ∃ R : Set X, IsOpen R ∧ x ∈ R ∧
      ∀ y ∈ W, y ∈ R → y ≤ b := by
  by_cases h : ∃ b ∈ W, x < b
  · obtain ⟨b,hb,hxb⟩ := h
    exact ⟨b,hb,Iio b,ho b,hxb,fun y _ hy => (show y < b from hy).le⟩
  · refine ⟨x,hx,univ,isOpen_univ,mem_univ _,?_⟩
    intro y hy _
    exact le_of_not_gt (fun hlt => h ⟨y,hy,hlt⟩)

theorem network_to_secondCountable {I : Type v} [Countable I] (N : I → Set X)
    (hn : Network N) (hc : ConvexBasis (X := X))
    (hl : ∀ a : X, IsOpen (Ioi a)) (hr : ∀ a : X, IsOpen (Iio a)) :
    SecondCountableTopology X := by
  let B : I × I → Set X := fun i => interior (hull (N i.1 ∪ N i.2))
  apply (TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds (s := range B) ?_ ?_).secondCountableTopology
    (countable_range B)
  · rintro _ ⟨i,rfl⟩
    exact isOpen_interior
  · intro x U hx hU
    obtain ⟨W,hW,hxW,hWU,hconv⟩ := hc x U hU hx
    obtain ⟨a,ha,L,hL,hxL,hleft⟩ := left_witness W x hxW hl
    obtain ⟨b,hb,R,hR,hxR,hright⟩ := right_witness W x hxW hr
    obtain ⟨i,hai,hi⟩ := hn a W hW ha
    obtain ⟨j,hbj,hj⟩ := hn b W hW hb
    refine ⟨B (i,j),mem_range_self _,?_,?_⟩
    · have hsub : W ∩ L ∩ R ⊆ hull (N i ∪ N j) := by
        intro y hy
        exact ⟨a,Or.inl hai,b,Or.inr hbj,hleft y hy.1.1 hy.1.2,hright y hy.1.1 hy.2⟩
      exact interior_maximal hsub ((hW.inter hL).inter hR) ⟨⟨hxW,hxL⟩,hxR⟩
    · apply Subset.trans interior_subset
      intro y hy
      obtain ⟨c,hc',d,hd',hcy,hyd⟩ := hy
      exact hWU (hconv c ((union_subset hi hj) hc') d ((union_subset hi hj) hd') y hcy hyd)

theorem compact_rect_secondCountable (K U V : ℕ → Set X)
    (hk : ∀ k, IsCompact (K k)) (hcov : ∀ x : X, ∃ k, x ∈ K k)
    (hrect : RectCover U V) (hc : ConvexBasis (X := X))
    (hl : ∀ a : X, IsOpen (Ioi a)) (hr : ∀ a : X, IsOpen (Iio a)) :
    SecondCountableTopology X :=
  network_to_secondCountable (compactNetwork K U) (compact_network K U V hk hcov hrect) hc hl hr

theorem compact_rect_metrizable [T3Space X] (K U V : ℕ → Set X)
    (hk : ∀ k, IsCompact (K k)) (hcov : ∀ x : X, ∃ k, x ∈ K k)
    (hrect : RectCover U V) (hc : ConvexBasis (X := X))
    (hl : ∀ a : X, IsOpen (Ioi a)) (hr : ∀ a : X, IsOpen (Iio a)) :
    TopologicalSpace.MetrizableSpace X := by
  letI := compact_rect_secondCountable K U V hk hcov hrect hc hl hr
  infer_instance

end Ordered
#print axioms compact_rect_metrizable
#print axioms compact_network
#print axioms network_to_secondCountable
#print axioms compact_rect_secondCountable
end RectangularNetwork
