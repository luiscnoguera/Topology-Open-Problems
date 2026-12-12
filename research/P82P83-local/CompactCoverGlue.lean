import Mathlib

open Set Topology TopologicalSpace
namespace CompactCoverGlue
universe u v w
variable {X : Type u} [TopologicalSpace X] {I : Type v}
variable {M : I → Type w} [∀ i, TopologicalSpace (M i)]

/-- A compact set in a Hausdorff space splits into finitely many compact
pieces subordinate to a specified open cover. -/
theorem compact_open_split [T2Space X] (K : Set X) (hK : IsCompact K)
    (V : I → Set X) (ho : ∀ i, IsOpen (V i)) (hcov : K ⊆ ⋃ i, V i) :
    ∃ J : Finset K, ∃ j : K → I, ∃ C : K → Set X,
      (∀ x, IsCompact (C x) ∧ C x ⊆ K ∧ C x ⊆ V (j x)) ∧
      K = ⋃ x ∈ J, C x := by
  classical
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hchoice : ∀ x : K, ∃ i, x.val ∈ V i :=
    fun x => mem_iUnion.mp (hcov x.property)
  choose j hj using hchoice
  have hlocal : ∀ x : K, ∃ U : Set K, IsCompact U ∧ x ∈ interior U ∧
      U ⊆ Subtype.val ⁻¹' V (j x) :=
    fun x => exists_compact_subset ((ho (j x)).preimage continuous_subtype_val) (hj x)
  choose D hD hin hDV using hlocal
  obtain ⟨J,hJ⟩ := isCompact_univ.elim_finite_subcover (fun x => interior (D x))
    (fun _ => isOpen_interior) (fun x _ => mem_iUnion.mpr ⟨x,hin x⟩)
  refine ⟨J,j,fun x => Subtype.val '' D x,fun x => ⟨(hD x).image continuous_subtype_val,
    ?_,?_⟩,?_⟩
  · rintro y ⟨z,_,rfl⟩
    exact z.property
  · rintro y ⟨z,hz,rfl⟩
    exact hDV x hz
  · apply Subset.antisymm
    · intro x hx
      obtain ⟨z,hz⟩ := mem_iUnion.mp (hJ (show (⟨x,hx⟩ : K) ∈ univ from trivial))
      obtain ⟨hJz,hxz⟩ := mem_iUnion.mp hz
      exact mem_iUnion.mpr ⟨z,mem_iUnion.mpr ⟨hJz,⟨⟨x,hx⟩,interior_subset hxz,rfl⟩⟩⟩
    · intro x hx
      obtain ⟨z,hz⟩ := mem_iUnion.mp hx
      obtain ⟨_,y,_,rfl⟩ := mem_iUnion.mp hz
      exact y.property

/-- The compact-covering part of gluing the local sources by a disjoint sum. -/
theorem compact_covering_sigma [T2Space X]
    (V : I → Set X) (ho : ∀ i, IsOpen (V i)) (hcov : ⋃ i, V i = univ)
    (f : ∀ i, M i → X)
    (lift : ∀ i K, IsCompact K → K ⊆ V i → ∃ L : Set (M i), IsCompact L ∧ f i '' L = K) :
    ∀ K : Set X, IsCompact K → ∃ L : Set (Sigma M), IsCompact L ∧
      (fun x : Sigma M => f x.1 x.2) '' L = K := by
  classical
  intro K hK
  obtain ⟨J,j,C,hC,heq⟩ := compact_open_split K hK V ho (by rw [hcov]; exact subset_univ _)
  have hl : ∀ x : K, ∃ L : Set (M (j x)), IsCompact L ∧ f (j x) '' L = C x :=
    fun x => lift (j x) (C x) (hC x).1 (hC x).2.2
  choose L hL hEq using hl
  refine ⟨⋃ x ∈ J, Sigma.mk (j x) '' L x,?_,?_⟩
  · exact J.finite_toSet.isCompact_biUnion (fun x _ => (hL x).image continuous_sigmaMk)
  · calc
      _ = ⋃ x ∈ J, C x := by
        simp only [image_iUnion,image_image]
        change (⋃ x ∈ J, f (j x) '' L x) = ⋃ x ∈ J, C x
        simp only [hEq]
      _ = K := heq.symm

omit [TopologicalSpace X] in
/-- A point-countable range cover retains separability of each glued fiber. -/
theorem separable_fiber_sigma (V : I → Set X) (y : X)
    (hpc : {i | y ∈ V i}.Countable)
    (f : ∀ i, M i → X) (hV : ∀ i, range (f i) ⊆ V i)
    (hsep : ∀ i, IsSeparable ((f i) ⁻¹' {y})) :
    IsSeparable ((fun x : Sigma M => f x.1 x.2) ⁻¹' {y}) := by
  let J := {i | y ∈ V i}
  letI : Countable J := hpc.to_subtype
  let A : J → Set (Sigma M) := fun i => Sigma.mk i.val '' ((f i.val) ⁻¹' {y})
  have hA : IsSeparable (⋃ i, A i) :=
    IsSeparable.iUnion (fun i => (hsep i.val).image continuous_sigmaMk)
  have he : (fun x : Sigma M => f x.1 x.2) ⁻¹' {y} = ⋃ i, A i := by
    ext z
    rcases z with ⟨i,x⟩
    constructor
    · intro hz
      have hy : f i x = y := mem_singleton_iff.mp hz
      have hi : i ∈ J := hV i ⟨x,hy⟩
      exact mem_iUnion.mpr ⟨⟨i,hi⟩, x,hz,rfl⟩
    · intro hz
      obtain ⟨⟨j,_⟩,w,hw,heq⟩ := mem_iUnion.mp hz
      have hh : Sigma.mk j w ∈ (fun x : Sigma M => f x.1 x.2) ⁻¹' {y} := hw
      simpa only [heq] using hh
  rw [he]
  exact hA

/-- Exact recomposition: one continuous compact-covering map with
separable fibers, on the same disjoint sum of local sources. -/
theorem point_countable_open_glue [T2Space X] (V : I → Set X)
    (ho : ∀ i, IsOpen (V i)) (hcov : ⋃ i, V i = univ)
    (hpc : ∀ y, {i | y ∈ V i}.Countable)
    (f : ∀ i, M i → X) (hc : ∀ i, Continuous (f i))
    (hV : ∀ i, range (f i) ⊆ V i)
    (hsep : ∀ i y, IsSeparable ((f i) ⁻¹' {y}))
    (lift : ∀ i K, IsCompact K → K ⊆ V i → ∃ L : Set (M i), IsCompact L ∧ f i '' L = K) :
    let g : Sigma M → X := fun x => f x.1 x.2
    Continuous g ∧ (∀ y, IsSeparable (g ⁻¹' {y})) ∧
      (∀ K : Set X, IsCompact K → ∃ L, IsCompact L ∧ g '' L = K) := by
  exact ⟨continuous_sigma hc,fun y => separable_fiber_sigma V y (hpc y) f hV (fun i => hsep i y),
    compact_covering_sigma V ho hcov f lift⟩

#print axioms point_countable_open_glue
#print axioms compact_open_split
#print axioms compact_covering_sigma
#print axioms separable_fiber_sigma
end CompactCoverGlue
