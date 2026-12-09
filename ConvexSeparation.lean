import Mathlib

/-! P20: convex separation is stronger than point separation, and
countable cellularity allows one to extract it from rectangular covers.
The common weak core of P18/P19 is included as an alternative hypothesis. -/
namespace ConvexSeparation
open Set Topology
set_option autoImplicit false
set_option warningAsError true
universe u
variable {X : Type u} [LinearOrder X] [TopologicalSpace X]

def Conv (W : Set X) : Prop :=
  ∀ a ∈ W, ∀ b ∈ W, ∀ z : X, a ≤ z → z ≤ b → z ∈ W

def ConvexBasis : Prop :=
  ∀ O : Set X, IsOpen O → ∀ x∈O, ∃ W : Set X,
    IsOpen W ∧ x∈W ∧ W⊆O ∧ Conv W

def Core (X : Type u) [LinearOrder X] [TopologicalSpace X] : Prop :=
  ∃ E : Set X, E.Countable ∧ ∀ W : Set X, IsOpen W → Conv W →
    ∀ x∈W, ∀ y∈W, x≠y → (W∩E).Nonempty

def Iso (X : Type u) [TopologicalSpace X] : Set X := {x | IsOpen ({x}:Set X)}

def CCC (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ (I : Set X) (U : X → Set X),
    (∀ i∈I, IsOpen (U i) ∧ (U i).Nonempty) →
    (∀ i∈I, ∀ j∈I, i≠j → Disjoint (U i) (U j)) → I.Countable

def RectCover (U V : ℕ → Set X) : Prop :=
  (∀ n, IsOpen (U n)) ∧ (∀ n, IsOpen (V n)) ∧
  (∀ n, Disjoint (U n) (V n)) ∧
    ∀ x y : X, x≠y → ∃ n, x∈U n ∧ y∈V n

theorem core_separable (hb : ConvexBasis (X := X)) (hi : (Iso X).Countable)
    (hc : Core X) : ∃ D : Set X, D.Countable ∧ Dense D := by
  obtain ⟨E,hE,he⟩ := hc
  refine ⟨E∪Iso X,hE.union hi,?_⟩
  intro x
  apply mem_closure_iff.mpr
  intro O ho hx
  obtain ⟨W,hw,hxW,hwo,hcv⟩ := hb O ho x hx
  by_cases h : ∃ y∈W, x≠y
  · obtain ⟨y,hy,hxy⟩ := h
    obtain ⟨z,hz,hze⟩ := he W hw hcv x hxW y hy hxy
    exact ⟨z,hwo hz,Or.inl hze⟩
  · have hW : W={x} := by
      ext y
      constructor
      · intro hy
        exact (not_ne_iff.mp (fun hh => h ⟨y,hy,hh⟩)).symm
      · intro hy
        have hey : y=x := hy
        simpa only [hey] using hxW
    exact ⟨x,hx,Or.inr (show IsOpen ({x}:Set X) from hW ▸ hw)⟩

omit [LinearOrder X] in
theorem dense_CCC (D : Set X) (hc : D.Countable) (hd : Dense D) : CCC X := by
  classical
  intro I U hu hdis
  have hw (i : I) : ∃ x : D, x.val ∈ U i.val := by
    obtain ⟨x,hx⟩ := (hu i i.property).2
    obtain ⟨y,hy,hyD⟩ := mem_closure_iff.mp (hd x) _ (hu i i.property).1 hx
    exact ⟨⟨y,hyD⟩,hy⟩
  choose f hf using hw
  have hinj : Function.Injective f := by
    intro i j hij
    apply Subtype.ext
    by_contra hne
    exact Set.disjoint_left.mp (hdis i i.property j j.property hne) (hf i)
      (by rw [hij]; exact hf j)
  letI : Countable D := hc.to_subtype
  letI : Countable I := hinj.countable
  exact Set.to_countable I

/-- Union of all convex open observations inside O containing x. -/
def bundle (O : Set X) (x : X) : Set X :=
  ⋃₀ {W : Set X | IsOpen W ∧ Conv W ∧ x∈W ∧ W⊆O}

theorem bundle_open (O : Set X) (x : X) : IsOpen (bundle O x) :=
  isOpen_sUnion (fun _ h => h.1)

theorem bundle_subset (O : Set X) (x : X) : bundle O x ⊆ O := by
  intro y hy
  obtain ⟨W,hW,hyW⟩ := mem_sUnion.mp hy
  exact hW.2.2.2 hyW

theorem bundle_conv (O : Set X) (x : X) : Conv (bundle O x) := by
  intro a ha b hb z haz hzb
  obtain ⟨U,hU,haU⟩ := mem_sUnion.mp ha
  obtain ⟨V,hV,hbV⟩ := mem_sUnion.mp hb
  by_cases h : z≤x
  · exact mem_sUnion.mpr ⟨U,hU,hU.2.1 a haU x hU.2.2.1 z haz h⟩
  · exact mem_sUnion.mpr ⟨V,hV,hV.2.1 x hV.2.2.1 b hbV z (le_of_not_ge h) hzb⟩

theorem bundle_self (hb : ConvexBasis (X := X)) (O : Set X) (ho : IsOpen O)
    (x : X) (hx : x∈O) : x∈bundle O x := by
  obtain ⟨W,hw,hxW,hsub,hconv⟩ := hb O ho x hx
  exact mem_sUnion.mpr ⟨W,⟨hw,hconv,hxW,hsub⟩,hxW⟩

theorem bundle_eq_of_mem (O : Set X) (x y : X) (hy : y∈bundle O x) :
    bundle O y = bundle O x := by
  obtain ⟨W,hW,hyW⟩ := mem_sUnion.mp hy
  have hx : x∈bundle O x := mem_sUnion.mpr ⟨W,hW,hW.2.2.1⟩
  have hxy : x∈bundle O y := mem_sUnion.mpr
    ⟨W,⟨hW.1,hW.2.1,hyW,hW.2.2.2⟩,hW.2.2.1⟩
  have union_conv (A B : Set X) (hA : Conv A) (hB : Conv B)
      (t : X) (htA : t∈A) (htB : t∈B) : Conv (A∪B) := by
    intro a ha b hb z haz hzb
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact Or.inl (hA a ha b hb z haz hzb)
    · by_cases hz : z≤t
      · exact Or.inl (hA a ha t htA z haz hz)
      · exact Or.inr (hB t htB b hb z (le_of_not_ge hz) hzb)
    · by_cases hz : z≤t
      · exact Or.inr (hB a ha t htB z haz hz)
      · exact Or.inl (hA t htA b hb z (le_of_not_ge hz) hzb)
    · exact Or.inr (hB a ha b hb z haz hzb)
  have hU : IsOpen (bundle O x ∪ bundle O y) :=
    (bundle_open O x).union (bundle_open O y)
  have hcv := union_conv _ _ (bundle_conv O x) (bundle_conv O y) x hx hxy
  have hsub := union_subset (bundle_subset O x) (bundle_subset O y)
  apply Subset.antisymm
  · intro z hz
    exact mem_sUnion.mpr ⟨_,⟨hU,hcv,Or.inl hx,hsub⟩,Or.inr hz⟩
  · intro z hz
    exact mem_sUnion.mpr ⟨_,⟨hU,hcv,Or.inl hy,hsub⟩,Or.inl hz⟩

theorem bundle_disjoint_or_eq (O : Set X) (x y : X) :
    Disjoint (bundle O x) (bundle O y) ∨ bundle O x = bundle O y := by
  classical
  by_cases h : ∃ z, z∈bundle O x ∧ z∈bundle O y
  · obtain ⟨z,hx,hy⟩ := h
    exact Or.inr ((bundle_eq_of_mem O x z hx).symm.trans (bundle_eq_of_mem O y z hy))
  · exact Or.inl (Set.disjoint_left.mpr (fun z hz hw => h ⟨z,hz,hw⟩))

def family (O : Set X) : Set (Set X) :=
  {W | ∃ x : X, x∈O ∧ W=bundle O x}

/-- CCC makes the family of distinct convex components countable.
The index representatives are selected only once for each distinct set. -/
theorem family_countable (hb : ConvexBasis (X := X)) (hccc : CCC X)
    (O : Set X) (ho : IsOpen O) : (family O).Countable := by
  classical
  have hw (W : family O) : ∃ x : X, x∈O ∧ W.val=bundle O x := W.property
  choose f hf hfEq using hw
  let I : Set X := range f
  have hI : I.Countable := by
    apply hccc I (bundle O)
    · rintro _ ⟨W,rfl⟩
      exact ⟨bundle_open _ _,⟨f W,bundle_self hb O ho (f W) (hf W)⟩⟩
    · rintro _ ⟨A,rfl⟩ _ ⟨B,rfl⟩ hne
      rcases bundle_disjoint_or_eq O (f A) (f B) with hd | he
      · exact hd
      · have hAB : A=B := Subtype.ext ((hfEq A).trans (he.trans (hfEq B).symm))
        exact False.elim (hne (congrArg f hAB))
  have hsub : family O ⊆ (bundle O) '' I := by
    intro W hW
    let t : family O := ⟨W,hW⟩
    exact ⟨f t,mem_range_self _,(hfEq t).symm⟩
  exact (hI.image _).mono hsub

def Separating (G : Set (Set X)) : Prop :=
  ∀ x y : X, x≠y → ∃ W∈G, x∈W ∧ y∉W

theorem convex_separation (hb : ConvexBasis (X := X)) (hccc : CCC X)
    (U V : ℕ → Set X) (hrect : RectCover U V) :
    ∃ G : Set (Set X), G.Countable ∧
      (∀ W∈G, IsOpen W ∧ Conv W) ∧ Separating G := by
  obtain ⟨hu,_,hd,hcov⟩ := hrect
  let G : Set (Set X) := ⋃ n : ℕ, family (U n)
  refine ⟨G,countable_iUnion (fun n => family_countable hb hccc _ (hu n)),?_,?_⟩
  · intro W hW
    obtain ⟨n,hn⟩ := mem_iUnion.mp hW
    obtain ⟨x,_,rfl⟩ := hn
    exact ⟨bundle_open _ _,bundle_conv _ _⟩
  · intro x y hxy
    obtain ⟨n,hxn,hyn⟩ := hcov x y hxy
    refine ⟨bundle (U n) x,mem_iUnion.mpr ⟨n,x,hxn,rfl⟩,
      bundle_self hb _ (hu n) x hxn,?_⟩
    intro hy
    exact Set.disjoint_left.mp (hd n) (bundle_subset _ _ hy) hyn

omit [LinearOrder X] [TopologicalSpace X] in
theorem generated_open (G : Set (Set X)) (A : Set X)
    (h : ∀ x∈A, ∃ W∈G, x∈W ∧ W⊆A) :
    @IsOpen X (TopologicalSpace.generateFrom G) A := by
  letI : TopologicalSpace X := TopologicalSpace.generateFrom G
  have he : A = ⋃₀ {W | W∈G ∧ W⊆A} := by
    ext x
    constructor
    · intro hx
      obtain ⟨W,hW,hxW,hsub⟩ := h x hx
      exact mem_sUnion.mpr ⟨W,⟨hW,hsub⟩,hxW⟩
    · intro hx
      obtain ⟨W,hW,hxW⟩ := mem_sUnion.mp hx
      exact hW.2 hxW
  rw [he]
  exact isOpen_sUnion (fun W hW => TopologicalSpace.isOpen_generateFrom_of_mem hW.1)

theorem convex_separating_secondCountable [OrderTopology X]
    (G : Set (Set X)) (hc : G.Countable) (ho : ∀ W∈G, IsOpen W ∧ Conv W)
    (hs : Separating G) : SecondCountableTopology X := by
  refine ⟨⟨G,hc,le_antisymm (le_generateFrom (fun W hW => (ho W hW).1)) ?_⟩⟩
  rw [OrderTopology.topology_eq_generate_intervals (α := X)]
  apply TopologicalSpace.le_generateFrom_iff_subset_isOpen.mpr
  rintro _ ⟨a,rfl | rfl⟩
  · apply generated_open
    intro x hx
    obtain ⟨W,hW,hxW,haW⟩ := hs x a (ne_of_gt hx)
    refine ⟨W,hW,hxW,?_⟩
    intro y hy
    change a < y
    by_cases h : a < y
    · exact h
    · exact False.elim (haW ((ho W hW).2 y hy x hxW a (le_of_not_gt h) hx.le))
  · apply generated_open
    intro x hx
    obtain ⟨W,hW,hxW,haW⟩ := hs x a (ne_of_lt hx)
    refine ⟨W,hW,hxW,?_⟩
    intro y hy
    change y < a
    by_cases h : y < a
    · exact h
    · exact False.elim (haW ((ho W hW).2 x hxW y hy a hx.le (le_of_not_gt h)))

theorem P20_CCC_excluded [OrderTopology X] [T3Space X]
    (hb : ConvexBasis (X := X)) (hccc : CCC X)
    (U V : ℕ → Set X) (hrect : RectCover U V) :
    TopologicalSpace.MetrizableSpace X := by
  obtain ⟨G,hG,ho,hs⟩ := convex_separation hb hccc U V hrect
  letI := convex_separating_secondCountable G hG ho hs
  infer_instance

theorem P20_core_excluded [OrderTopology X] [T3Space X]
    (hb : ConvexBasis (X := X)) (hi : (Iso X).Countable) (hc : Core X)
    (U V : ℕ → Set X) (hrect : RectCover U V) :
    TopologicalSpace.MetrizableSpace X := by
  obtain ⟨D,hD,hd⟩ := core_separable hb hi hc
  exact P20_CCC_excluded hb (dense_CCC D hD hd) U V hrect

#print axioms family_countable
#print axioms convex_separating_secondCountable
#print axioms P20_CCC_excluded
#print axioms P20_core_excluded
end ConvexSeparation
