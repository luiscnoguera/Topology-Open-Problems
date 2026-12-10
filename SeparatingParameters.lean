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


namespace SeparatingParameters
open Set Topology TopologicalSpace
set_option autoImplicit false
set_option warningAsError true
universe u v
variable {X : Type u} {P : Type v} [TopologicalSpace X] [TopologicalSpace P]

/-- Continuity in the parameter preserves a strict separation on a
neighborhood of that parameter. Dense parameter sets therefore suffice. -/
omit [TopologicalSpace X] in
theorem dense_parameters (D : Set P) (hd : Dense D) (f : P → X → ℝ)
    (hc : ∀ x, Continuous (fun p => f p x))
    (hs : ∀ x y : X, x ≠ y → ∃ p, f p x ≠ f p y) :
    ∀ x y : X, x ≠ y → ∃ p : D, f p.val x ≠ f p.val y := by
  intro x y hxy
  obtain ⟨p,hp⟩ := hs x y hxy
  let O : Set P := {q | f q x ≠ f q y}
  have hO : IsOpen O := by
    change IsOpen {q | f q x ≠ f q y}
    have h : IsOpen {q : P | f q x - f q y ≠ 0} := isOpen_ne.preimage ((hc x).sub (hc y))
    simpa only [sub_ne_zero] using h
  obtain ⟨q,hq,hqD⟩ := mem_closure_iff.mp (hd p) O hO hp
  exact ⟨⟨q,hqD⟩,hq⟩

/-- Countably many continuous functions give a countable rectangular
cover of the full off-diagonal, without a metric on X. -/
theorem functions_to_rect {I : Type v} [Countable I]
    (f : I → X → ℝ) (hc : ∀ i, Continuous (f i))
    (hs : ∀ x y : X, x ≠ y → ∃ i, f i x ≠ f i y) :
    ∃ U V : ℕ → Set X, ConvexSeparation.RectCover U V := by
  classical
  let J := Option (I × ℚ × Bool)
  letI : Nonempty J := ⟨none⟩
  obtain ⟨e,he⟩ := exists_surjective_nat J
  let U : J → Set X := fun j => match j with
    | none => ∅
    | some (i,r,false) => {x | f i x < (r:ℝ)}
    | some (i,r,true) => {x | (r:ℝ) < f i x}
  let V : J → Set X := fun j => match j with
    | none => ∅
    | some (i,r,false) => {x | (r:ℝ) < f i x}
    | some (i,r,true) => {x | f i x < (r:ℝ)}
  have hu (j : J) : IsOpen (U j) := by
    rcases j with _ | ⟨i,r,b⟩
    · exact isOpen_empty
    · cases b
      · exact isOpen_lt (hc i) continuous_const
      · exact isOpen_lt continuous_const (hc i)
  have hv (j : J) : IsOpen (V j) := by
    rcases j with _ | ⟨i,r,b⟩
    · exact isOpen_empty
    · cases b
      · exact isOpen_lt continuous_const (hc i)
      · exact isOpen_lt (hc i) continuous_const
  have hdis (j : J) : Disjoint (U j) (V j) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    rcases j with _ | ⟨i,r,b⟩
    · exact hx
    · cases b
      · exact (not_lt_of_ge (show (r:ℝ) ≤ f i x from (show (r:ℝ) < f i x from hy).le)) hx
      · exact (not_lt_of_ge (show (r:ℝ) ≤ f i x from (show (r:ℝ) < f i x from hx).le)) hy
  refine ⟨U ∘ e,V ∘ e,fun n => hu (e n),fun n => hv (e n),fun n => hdis (e n),?_⟩
  intro x y hxy
  obtain ⟨i,hi⟩ := hs x y hxy
  rcases lt_or_gt_of_ne hi with h | h
  · obtain ⟨r,hr,hs⟩ := exists_rat_btwn h
    obtain ⟨n,hn⟩ := he (some (i,r,false))
    exact ⟨n,by change x∈U (e n); rw [hn]; exact hr,
      by change y∈V (e n); rw [hn]; exact hs⟩
  · obtain ⟨r,hr,hs⟩ := exists_rat_btwn h
    obtain ⟨n,hn⟩ := he (some (i,r,true))
    exact ⟨n,by change x∈U (e n); rw [hn]; exact hs,
      by change y∈V (e n); rw [hn]; exact hr⟩

/-- The off-diagonal of a separable Hausdorff space has a countable
dense parameter set, even though it need not be Lindelöf. -/
abbrev Off (X : Type u) := {p : X × X // p.1 ≠ p.2}

theorem offdiag_dense [T2Space X] (D : Set X) (hD : D.Countable) (hd : Dense D) :
    ∃ E : Set (Off X), E.Countable ∧ Dense E := by
  let E : Set (Off X) := {p | p.val.1∈D ∧ p.val.2∈D}
  have hE : E.Countable := (hD.prod hD).preimage Subtype.val_injective
  refine ⟨E,hE,?_⟩
  intro p
  apply mem_closure_iff.mpr
  intro O hO hp
  obtain ⟨W,hW,hpre⟩ := isOpen_induced_iff.mp hO
  have hpW : p.val∈W := by
    change p ∈ Subtype.val ⁻¹' W
    rw [hpre]
    exact hp
  obtain ⟨U,V,hU,hV,hx,hy,hsub⟩ := isOpen_prod_iff.mp hW p.val.1 p.val.2 hpW
  obtain ⟨L,R,hL,hR,hxL,hyR,hdis⟩ := t2_separation p.property
  obtain ⟨a,ha,haD⟩ := mem_closure_iff.mp (hd p.val.1) (U∩L) (hU.inter hL) ⟨hx,hxL⟩
  obtain ⟨b,hb,hbD⟩ := mem_closure_iff.mp (hd p.val.2) (V∩R) (hV.inter hR) ⟨hy,hyR⟩
  have hab : a≠b := fun he => Set.disjoint_left.mp hdis ha.2 (he.symm ▸ hb.2)
  let q : Off X := ⟨(a,b),hab⟩
  refine ⟨q,?_,⟨haD,hbD⟩⟩
  rw [← hpre]
  exact hsub ⟨ha.1,hb.1⟩

/-- P32 in the separable case: joint continuity can be compressed to
countable parameters, and the P20 convex-separation theorem applies. -/
theorem P32_separable_case [LinearOrder X] [OrderTopology X] [T3Space X]
    (hb : ConvexSeparation.ConvexBasis (X:=X))
    (D : Set X) (hD : D.Countable) (hd : Dense D)
    (f : Off X × X → ℝ) (hf : Continuous f)
    (hs : ∀ p : Off X, f (p,p.val.1) ≠ f (p,p.val.2)) :
    TopologicalSpace.MetrizableSpace X := by
  obtain ⟨E,hE,he⟩ := offdiag_dense D hD hd
  letI : Countable E := hE.to_subtype
  let g : Off X → X → ℝ := fun p x => f (p,x)
  have hc (x : X) : Continuous (fun p => g p x) :=
    hf.comp (continuous_id.prodMk continuous_const)
  have hsep (x y : X) (hxy : x≠y) : ∃ p, g p x ≠ g p y :=
    ⟨⟨(x,y),hxy⟩,hs ⟨(x,y),hxy⟩⟩
  obtain ⟨U,V,hrect⟩ := functions_to_rect (fun p : E => g p.val)
    (fun p => hf.comp (continuous_const.prodMk continuous_id))
    (dense_parameters E he g hc hsep)
  exact ConvexSeparation.P20_CCC_excluded hb (ConvexSeparation.dense_CCC D hD hd) U V hrect

#print axioms dense_parameters
#print axioms functions_to_rect
#print axioms offdiag_dense
#print axioms P32_separable_case
end SeparatingParameters
