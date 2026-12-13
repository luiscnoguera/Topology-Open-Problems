import Witness
import Domain
open DomainTest
open TopologicalSpace FunctionCertificates.Concordance
open Set Cardinal FunctionCertificates DissonantProjection
namespace T1Test
universe u
variable {K D Z : Type u} {κ : Cardinal.{u}}
noncomputable section

theorem outside (hd : κ < #D) {B : Set D} (hb : #B ≤ κ) : Bᶜ.Nonempty := by
  by_contra! hn
  apply not_le.mpr hd
  rw [← mk_univ]
  exact (mk_le_mk_of_subset (show Set.univ ⊆ B from fun x _ => by
    by_contra hx
    exact (show x ∈ (∅ : Set D) from hn ▸ (show x ∈ Bᶜ from hx)).elim)).trans hb

def wide (hk : ℵ₀ ≤ κ) (K D : Type u) [TopologicalSpace K] : TopologicalSpace (K × D) where
  IsOpen U := ∀ x ∈ U, ∃ V : Set K, IsOpen V ∧ x.1 ∈ V ∧
    ∃ B : Set D, #B ≤ κ ∧ V ×ˢ Bᶜ ⊆ U
  isOpen_univ := fun _ _ => ⟨univ,isOpen_univ,trivial,∅,((mk_le_aleph0_iff.mpr countable_empty).trans hk),subset_univ _⟩
  isOpen_inter U V hU hV x h := by
    obtain ⟨S,hS,hs,A,ha,h1⟩ := hU x h.1
    obtain ⟨T,hT,ht,B,hb,h2⟩ := hV x h.2
    refine ⟨S ∩ T,hS.inter hT,⟨hs,ht⟩,A ∪ B,P68.smallUnion hk ha hb,?_⟩
    exact fun y hy => ⟨h1 ⟨hy.1.1,fun e => hy.2 (Or.inl e)⟩,
      h2 ⟨hy.1.2,fun e => hy.2 (Or.inr e)⟩⟩
  isOpen_sUnion C h x hx := by
    obtain ⟨U,hu,hxu⟩ := mem_sUnion.mp hx
    obtain ⟨S,hS,hs,A,ha,h1⟩ := h U hu x hxu
    exact ⟨S,hS,hs,A,ha,h1.trans (subset_sUnion_of_mem hu)⟩

theorem finiteBelow {X : Type u} [TopologicalSpace X]
    (ho : ∀ B : Set X, B.Countable → IsOpen Bᶜ)
    {A : Set X} (ha : Below A Set.univ) : A.Finite := by
  classical
  by_contra h
  let e := Set.Infinite.natEmbedding A h
  let b : ℕ → X := fun n => (e n).val
  have hi : Function.Injective b := fun i j he => e.injective (Subtype.ext he)
  let U (n : ℕ) := (range b \ {b n})ᶜ
  have hu (n : ℕ) : IsOpen (U n) := ho _ ((countable_range b).mono (fun _ h => h.1))
  have hc : Set.univ ⊆ ⋃₀ range U := by
    intro x _
    by_cases hx : x ∈ range b
    · obtain ⟨n,rfl⟩ := hx
      exact mem_sUnion.mpr ⟨U n,mem_range_self n,fun h' => h'.2 rfl⟩
    · exact mem_sUnion.mpr ⟨U 0,mem_range_self _,fun h' => hx h'.1⟩
  obtain ⟨t,ht,hs⟩ := ha _ (by rintro _ ⟨n,rfl⟩; exact hu n) hc
  have he (V : Set X) (hv : V ∈ t) : ∃ n, U n = V := ht V hv
  choose! g hg using he
  obtain ⟨n,hn⟩ := (Set.infinite_univ.diff (t.image g).finite_toSet).nonempty
  obtain ⟨V,hv,hb⟩ := mem_sUnion.mp (hs (e n).property)
  rw [← hg V hv] at hb
  exact hb ⟨mem_range_self n,fun eq => hn.2 ((hi (show b n = b (g V) from eq)).symm ▸
    Finset.mem_image_of_mem g hv)⟩

theorem bad [TopologicalSpace K] [CompactSpace K] [T1Space K] [Infinite K]
    [Nonempty D] (hk : ℵ₀ ≤ κ) (hd : κ < #D) :
    letI := wide hk K D
    T1Space (K × D) ∧ ¬ Consonant (K × D) ∧ ¬ CoreCompact (K × D) := by
  letI := wide hk K D
  have small {A : Type u} {B : Set A} (h : B.Countable) : #B ≤ κ :=
    (mk_le_aleph0_iff.mpr h).trans hk
  have hp : Continuous (Prod.fst : K × D → K) := by
    apply continuous_def.mpr
    intro U hu x hx
    exact ⟨U,hu,hx,∅,small countable_empty,fun _ h => h.1⟩
  have hop : IsOpenMap (Prod.fst : K × D → K) := by
    intro U hu
    apply isOpen_iff_forall_mem_open.mpr
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨V,hv,hxv,B,hb,h⟩ := hu x hx
    obtain ⟨d,hd'⟩ := outside hd hb
    exact ⟨V,fun k hk' => ⟨(k,d),h ⟨hk',hd'⟩,rfl⟩,hv,hxv⟩
  have ho : ∀ B : Set (K × D), B.Countable → IsOpen Bᶜ := by
    intro B hb x _
    exact ⟨univ,isOpen_univ,trivial,Prod.snd '' B,small (smallExclusions _ hb),
      fun y hy he => hy.2 ⟨y,he,rfl⟩⟩
  refine ⟨⟨fun x => isOpen_compl_iff.mp (ho _ (countable_singleton x))⟩,?_⟩
  constructor
  · intro hc
    obtain ⟨A,ha,he⟩ := liftFull Prod.fst hp hop
      (fun k => ⟨(k,Classical.arbitrary D),rfl⟩) hc
    exact Set.infinite_univ (he ▸ Set.Finite.image Prod.fst (finiteCompact ho A ha))

  intro hc
  let x := Classical.arbitrary (K × D)
  obtain ⟨V,hv,hx,hb⟩ := hc _ isOpen_univ x (mem_univ x)
  obtain ⟨S,_,hm,B,hs,hr⟩ := hv x hx
  have hf := (finiteBelow ho hb).image Prod.snd
  obtain ⟨d,h⟩ := outside hd (P68.smallUnion hk hs (small hf.countable))
  exact h (Or.inr ⟨(x.1,d),hr ⟨hm,fun e => h (Or.inl e)⟩,rfl⟩)

theorem invisible [TopologicalSpace Z] (hz : #(Set Z) ≤ κ)
    (hn : ¬ SierpinskiPair Z) (hk : ℵ₀ ≤ κ) (hd : κ < #D) [Nonempty D] :
    letI := wide hk (CofiniteTopology D) D
    coTopology (CofiniteTopology D × D) Z = isTopology (CofiniteTopology D × D) Z ∧ Concordant (CofiniteTopology D × D) Z := by
  classical
  let X := CofiniteTopology D × D
  letI := wide hk (CofiniteTopology D) D
  let b : X := (CofiniteTopology.of (Classical.arbitrary D),Classical.arbitrary D)
  have hconstant (f : X → Z) (hf : Continuous f) (W : Set Z) (hW : IsOpen W) :
      ∀ x, f x∈W ↔ f b∈W := by
    have rect (V : Set Z) : ∃ A B : Set D, #A ≤ κ ∧ #B ≤ κ ∧
        (IsOpen V → (f ⁻¹' V).Nonempty → ∀ a ∉ A, ∀ d ∉ B,
          f (CofiniteTopology.of a,d) ∈ V) := by
      by_cases h : IsOpen V ∧ (f ⁻¹' V).Nonempty
      · obtain ⟨hv,x,hx⟩ := h
        obtain ⟨S,hs,hm,B,hB,hr⟩ := hf.isOpen_preimage V hv x hx
        have ha := ((CofiniteTopology.isOpen_iff.mp hs ⟨_,hm⟩).image
          (@CofiniteTopology.of D).symm).countable
        refine ⟨_,B,(mk_le_aleph0_iff.mpr ha).trans hk,hB,fun _ _ a ha' d h => hr ⟨?_,h⟩⟩
        exact of_not_not fun e => ha' ⟨CofiniteTopology.of a,e,rfl⟩
      · exact ⟨∅,∅,by simp,by simp,fun hv he => (h ⟨hv,he⟩).elim⟩
    choose A B hA hB hr using rect
    obtain ⟨a,ha⟩ := outside hd (P68.smallMany hk hz hA)
    obtain ⟨d,hd'⟩ := outside hd (P68.smallMany hk hz hB)
    let c : X := (CofiniteTopology.of a,d)
    have hs (x : X) (V : Set Z) (hv : IsOpen V) (hx : f x ∈ V) : f c ∈ V :=
      hr V hv ⟨x,hx⟩ a (fun e => ha (mem_iUnion.mpr ⟨V,e⟩)) d
        (fun e => hd' (mem_iUnion.mpr ⟨V,e⟩))
    have back (x : X) (h : f c ∈ W) : f x ∈ W :=
      of_not_not fun e => hn ⟨f c,f x,hs x,W,hW,h,e⟩
    exact fun x => ⟨fun h => back b (hs x W hW h),fun h => back x (hs b W hW h)⟩
  have he : @Continuous (C(X,Z) × X) Z
      (@instTopologicalSpaceProd _ _ (coTopology X Z) inferInstance)
      inferInstance (fun z => z.1 z.2) := by
    letI : TopologicalSpace C(X,Z) := coTopology X Z
    apply continuous_def.mpr
    intro W hW
    have eq : (fun z : C(X,Z) × X => z.1 z.2) ⁻¹' W = coTest {b} W ×ˢ Set.univ := by
      ext z
      change z.1 z.2 ∈ W ↔ z.1 ∈ coTest {b} W ∧ z.2 ∈ (Set.univ : Set X)
      simp only [mem_univ, and_true]
      constructor
      · intro hz x hx
        simpa only [mem_singleton_iff.mp hx] using (hconstant z.1 z.1.continuous W hW z.2).mp hz
      · intro hz
        exact (hconstant z.1 z.1.continuous W hW z.2).mpr (hz (mem_singleton b))
    rw [eq]
    have hopen : IsOpen (coTest {b} W) :=
      isOpen_generateFrom_of_mem ⟨{b}, W, isCompact_singleton, hW, rfl⟩
    exact hopen.prod isOpen_univ
  have h1 : splitTopology X Z ≤ isTopology X Z := split_finest _ isbell_splitting
  have h2 : isTopology X Z ≤ coTopology X Z := is_finer_co
  have h3 : coTopology X Z ≤ splitTopology X Z := split_le_conjoining _ he
  exact ⟨le_antisymm (h3.trans h1) h2, le_antisymm (h2.trans h3) h1⟩

theorem examples {I : Type u} (Y : I → Type u) [∀ i, TopologicalSpace (Y i)]
    (hn : ∀ i, ¬ SierpinskiPair (Y i)) :
    ∃ (X : Type u) (_ : TopologicalSpace X), T1Space X ∧ ¬ Consonant X ∧
      ¬ Concordant X (X × Bit.{u}) ∧ ¬ P68.HarmonicFor X (X × Bit.{u}) ∧
      ∀ i, coTopology X (Y i) = isTopology X (Y i) ∧ Concordant X (Y i) := by
  let k : Cardinal.{u} := max ℵ₀ #(Σ i, Set (Y i))
  have hk : ℵ₀ ≤ k := le_max_left _ _
  let D := k.out → Bool
  have hd : k < #D := by
    unfold D
    rw [mk_arrow,mk_bool,lift_ofNat,lift_uzero,mk_out]
    exact cantor k
  let K := CofiniteTopology D
  have hi : Infinite K := aleph0_le_mk_iff.mp (by
    rw [← mk_congr (@CofiniteTopology.of D)]
    exact hk.trans hd.le)
  letI : TopologicalSpace k.out := ⊥
  have hc : CompactSpace K := by
    refine ⟨?_⟩
    have h := isCompact_univ.image (@CofiniteTopology.continuous_of D _ _)
    rwa [image_univ,Equiv.range_eq_univ] at h
  obtain ⟨ht,ha,hc0⟩ := bad (K := K) hk hd
  letI := wide hk K D
  have fail : ¬ Concordant (K × D) ((K × D) × Bit.{u}) :=
    fun h => hc0 (concordanceCore.mp ((productConcordance bitPair).mp h))
  refine ⟨K × D,wide hk K D,ht,ha,fail,fun h => fail h.2,fun i => invisible ?_ (hn i) hk hd⟩
  let e : Set (Y i) → (Σ j, Set (Y j)) := fun U => ⟨i,U⟩
  have hinj : Function.Injective e := by
    intro a b h
    simpa [e] using h
  rw [← mk_range_eq e hinj]
  exact (mk_set_le (range e)).trans (le_max_right _ _)

theorem classification (Z : Type u) [TopologicalSpace Z] :
    ((∀ (X : Type u) [TopologicalSpace X] [T1Space X],
      coTopology X Z = isTopology X Z → Consonant X) ↔ SierpinskiPair Z) ∧
    ((∀ (X : Type u) [TopologicalSpace X] [T1Space X],
      coTopology X Z = isTopology X Z ∧ Concordant X Z → Consonant X) ↔
      SierpinskiPair Z) := by
  have nec (h : ∀ (X : Type u) [TopologicalSpace X] [T1Space X],
      coTopology X Z = isTopology X Z ∧ Concordant X Z → Consonant X) :
      SierpinskiPair Z := by
    by_contra hn
    obtain ⟨X,t,ht,hx,_,_,he⟩ := examples (fun _ : PUnit.{u+1} => Z) (fun _ => hn)
    exact hx (h X (he PUnit.unit))
  have suff (h : SierpinskiPair Z) (X : Type u) [TopologicalSpace X] :
      coTopology X Z = isTopology X Z → Consonant X := by
    obtain ⟨p,q,hpq,W,hW,hp,hq⟩ := h
    exact (sierpinski_topology_detector p q hpq W hW hp hq).mp
  exact ⟨⟨fun h => nec (fun X _ _ he => h X he.1),fun h X _ _ => suff h X⟩,
    ⟨nec,fun h X _ _ he => suff h X he.1⟩⟩

#print axioms outside
#print axioms finiteBelow
#print axioms bad
#print axioms invisible
#print axioms examples
#print axioms classification
