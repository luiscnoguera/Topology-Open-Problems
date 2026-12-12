import Mathlib

namespace WeakBaseTransfer
open Set Filter Topology
universe u v
variable {X : Type u} [TopologicalSpace X]

structure WeakBase (X : Type u) [TopologicalSpace X] where
  sets : X → Set (Set X)
  center : ∀ x S, S ∈ sets x → x ∈ S
  inhabited : ∀ x, (sets x).Nonempty
  directed : ∀ x S T, S ∈ sets x → T ∈ sets x →
    ∃ R ∈ sets x, R ⊆ S ∧ R ⊆ T
  open_iff : ∀ U : Set X, IsOpen U ↔ ∀ x ∈ U, ∃ S ∈ sets x, S ⊆ U

structure CountableWeakBase (X : Type u) [TopologicalSpace X] where
  sets : X → ℕ → Set X
  center : ∀ x n, x ∈ sets x n
  mono : ∀ x, Antitone (sets x)
  open_iff : ∀ U : Set X, IsOpen U ↔ ∀ x ∈ U, ∃ n, sets x n ⊆ U

def CountableWeakBase.toWeakBase (B : CountableWeakBase X) : WeakBase X where
  sets x := range (B.sets x)
  center := by
    rintro x S ⟨n,rfl⟩
    exact B.center x n
  inhabited x := ⟨B.sets x 0,⟨0,rfl⟩⟩
  directed := by
    rintro x S T ⟨n,rfl⟩ ⟨m,rfl⟩
    exact ⟨B.sets x (max n m),⟨_,rfl⟩,B.mono x (le_max_left _ _),
      B.mono x (le_max_right _ _)⟩
  open_iff := by
    intro U
    rw [B.open_iff]
    constructor
    · intro h x hx
      obtain ⟨n,hn⟩ := h x hx
      exact ⟨B.sets x n,⟨n,rfl⟩,hn⟩
    · intro h x hx
      obtain ⟨S,⟨n,rfl⟩,hS⟩ := h x hx
      exact ⟨n,hS⟩

def CountableWeakBase.tail (B : CountableWeakBase X) (cut : X → ℕ) :
    CountableWeakBase X where
  sets x n := B.sets x (cut x + n)
  center x n := B.center x _
  mono x := fun _ _ h => B.mono x (Nat.add_le_add_left h _)
  open_iff := by
    intro U
    constructor
    · intro h x hx
      obtain ⟨n,hn⟩ := (B.open_iff U).mp h x hx
      exact ⟨n,(B.mono x (by omega : n ≤ cut x + n)).trans hn⟩
    · intro h
      apply (B.open_iff U).mpr
      intro x hx
      obtain ⟨n,hn⟩ := h x hx
      exact ⟨cut x+n,hn⟩

/-- Every assigned weak-base set is a sequential neighborhood, even for an
uncountable weak base. Remove finitely many bad initial terms at other points. -/
theorem weakset_sequential [T2Space X] (B : WeakBase X) (x : X)
    (S : Set X) (hS : S ∈ B.sets x) (g : ℕ → X) (hg : Tendsto g atTop (𝓝 x)) :
    ∀ᶠ n in atTop, g n ∈ S := by
  classical
  let A : Set X := {z | ∃ n, g n = z ∧ z ∉ S}
  have hxS := B.center x S hS
  have hxA : x ∈ Aᶜ := by
    rintro ⟨n,_,hn⟩
    exact hn hxS
  have hO : IsOpen Aᶜ := by
    apply (B.open_iff _).mpr
    intro y hy
    by_cases he : y = x
    · subst y
      exact ⟨S,hS,fun z hz hzA => hzA.choose_spec.2 hz⟩
    · obtain ⟨V,W,hV,hW,hyV,hxW,hd⟩ := t2_separation he
      obtain ⟨N,hN⟩ := eventually_atTop.mp (tendsto_nhds.mp hg W hW hxW)
      let F : Set X := A ∩ ↑((Finset.range N).image g)
      have hFin : F.Finite :=
        (Finset.finite_toSet ((Finset.range N).image g)).subset inter_subset_right
      have hVo : IsOpen (V \ F) := hV.inter hFin.isClosed.isOpen_compl
      have hyVF : y ∈ V \ F := ⟨hyV,fun h => hy h.1⟩
      obtain ⟨R,hR,hRV⟩ := (B.open_iff _).mp hVo y hyVF
      refine ⟨R,hR,hRV.trans ?_⟩
      intro z hz hzA
      obtain ⟨n,hn,hnS⟩ := hzA
      subst z
      by_cases hnN : N ≤ n
      · exact Set.disjoint_left.mp hd hz.1 (hN n hnN)
      · exact hz.2 ⟨⟨n,rfl,hnS⟩,Finset.mem_image.mpr
          ⟨n,Finset.mem_range.mpr (by omega),rfl⟩⟩
  filter_upwards [tendsto_nhds.mp hg Aᶜ hO hxA] with n hn
  exact Classical.byContradiction (fun hbad => hn ⟨n,rfl,hbad⟩)

theorem countable_test_of_no_sequence (B : CountableWeakBase X) (x : X)
    (A : Set X) (h : ¬ ∃ g : ℕ → X, (∀ n, g n ∈ A) ∧ Tendsto g atTop (𝓝 x)) :
    ∃ n, B.sets x n ⊆ Aᶜ := by
  classical
  by_contra hn
  have hbad : ∀ n, ∃ a, a ∈ A ∧ a ∈ B.sets x n := by
    intro n
    have hsub : ¬ B.sets x n ⊆ Aᶜ := fun hs => hn ⟨n,hs⟩
    obtain ⟨a,ha,hna⟩ := not_subset.mp hsub
    exact ⟨a,by simpa using hna,ha⟩
  choose g hA hB using hbad
  apply h
  refine ⟨g,hA,tendsto_nhds.mpr ?_⟩
  intro U hU hxU
  obtain ⟨n,hnU⟩ := (B.open_iff U).mp hU x hxU
  exact eventually_atTop.mpr ⟨n,fun m hm => hnU (B.mono x hm (hB m))⟩

def KNetwork (B : WeakBase X) : Prop :=
  ∀ K : Set X, IsCompact K → ∀ U : Set X, IsOpen U → K ⊆ U →
    ∃ F : Finset (Set X), (∀ S ∈ F, ∃ x, S ∈ B.sets x) ∧
      (∀ S ∈ F, S ⊆ U) ∧ K ⊆ ⋃ S ∈ F, S

def CompactFrechet (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ K : Set X, IsCompact K → ∀ A : Set X, A ⊆ K → ∀ x ∈ K,
    x ∈ closure A → ∃ g : ℕ → X, (∀ n, g n ∈ A) ∧ Tendsto g atTop (𝓝 x)

/-- The known positive implication, with actual compactness and closure. -/
theorem compactFrechet_kNetwork [T2Space X] (h : CompactFrechet X)
    (B : WeakBase X) : KNetwork B := by
  classical
  intro K hK U hU hKU
  have hs : ∀ x : K, ∃ S ∈ B.sets x, S ⊆ U :=
    fun x => (B.open_iff U).mp hU x (hKU x.property)
  choose S hS hSU using hs
  have hxcl : ∀ x : K, (x : X) ∉ closure (K \ S x) := by
    intro x hx
    obtain ⟨g,hg,hconv⟩ := h K hK _ diff_subset x x.property hx
    obtain ⟨N,hN⟩ := eventually_atTop.mp (weakset_sequential B x (S x) (hS x) g hconv)
    exact (hg N).2 (hN N le_rfl)
  let V (x : K) : Set X := (closure (K \ S x))ᶜ
  have hVo : ∀ x, IsOpen (V x) := fun _ => isClosed_closure.isOpen_compl
  have hcov : K ⊆ ⋃ x : K, V x := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,hxcl ⟨x,hx⟩⟩
  obtain ⟨F,hF⟩ := hK.elim_finite_subcover V hVo hcov
  refine ⟨F.image S,?_,?_,?_⟩
  · intro T hT
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hT
    exact ⟨x,hS x⟩
  · intro T hT
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hT
    exact hSU x
  · intro y hy
    obtain ⟨x,hx⟩ := mem_iUnion.mp (hF hy)
    obtain ⟨hxF,hyV⟩ := mem_iUnion.mp hx
    apply mem_iUnion.mpr
    refine ⟨S x,mem_iUnion.mpr ⟨Finset.mem_image.mpr ⟨x,hxF,rfl⟩,?_⟩⟩
    by_contra hnot
    exact hyV (subset_closure ⟨hy,hnot⟩)

/-- A non-Fréchet compact witness produces an actual cofinal tail weak base
which does not cover that compact set by finitely many of its members. -/
theorem nonFrechet_bad_base [T2Space X] (B : CountableWeakBase X)
    (K A : Set X) (hK : IsCompact K) (hAK : A ⊆ K) (x : X)
    (hx : x ∈ closure A)
    (hseq : ¬ ∃ g : ℕ → X, (∀ n, g n ∈ A) ∧ Tendsto g atTop (𝓝 x)) :
    ∃ C : CountableWeakBase X, ¬ KNetwork C.toWeakBase := by
  classical
  obtain ⟨n0,hn0⟩ := countable_test_of_no_sequence B x A hseq
  have hcut : ∀ y : X, ∃ n : ℕ,
      (y = x → B.sets y n ⊆ Aᶜ) ∧ (y ≠ x → x ∉ closure (B.sets y n)) := by
    intro y
    by_cases hy : y = x
    · subst y
      exact ⟨n0,fun _ => hn0,fun h => False.elim (h rfl)⟩
    · obtain ⟨V,W,hV,hW,hyV,hxW,hd⟩ := t2_separation hy
      obtain ⟨n,hn⟩ := (B.open_iff V).mp hV y hyV
      refine ⟨n,fun h => False.elim (hy h),fun _ hc => ?_⟩
      have hsub : B.sets y n ⊆ Wᶜ :=
        fun _ hz hw => Set.disjoint_left.mp hd (hn hz) hw
      exact (closure_minimal hsub hW.isClosed_compl hc) hxW
  choose cut hcut using hcut
  let C := B.tail cut
  refine ⟨C,?_⟩
  intro hnet
  obtain ⟨F,hF,_,hcover⟩ := hnet K hK univ isOpen_univ (subset_univ _)
  let G := F.filter (fun S => x ∉ closure S)
  have hclosed : IsClosed (⋃ S ∈ G, closure S) :=
    isClosed_biUnion_finset fun _ _ => isClosed_closure
  have hA : A ⊆ ⋃ S ∈ G, closure S := by
    intro a ha
    obtain ⟨S,hSF⟩ := mem_iUnion.mp (hcover (hAK ha))
    obtain ⟨hS,haS⟩ := mem_iUnion.mp hSF
    obtain ⟨y,⟨n,he⟩⟩ := hF S hS
    have hs : S ⊆ B.sets y (cut y) := by
      rw [← he]
      exact B.mono y (by omega : cut y ≤ cut y + n)
    have hy : y ≠ x := by
      intro hy
      exact (hcut y).1 hy (hs haS) ha
    have hxS : x ∉ closure S := fun h => (hcut y).2 hy (closure_mono hs h)
    exact mem_iUnion.mpr ⟨S,mem_iUnion.mpr
      ⟨Finset.mem_filter.mpr ⟨hS,hxS⟩,subset_closure haS⟩⟩
  obtain ⟨S,hS⟩ := mem_iUnion.mp (closure_minimal hA hclosed hx)
  obtain ⟨hSG,hxS⟩ := mem_iUnion.mp hS
  exact (Finset.mem_filter.mp hSG).2 hxS

theorem all_weak_bases_iff_compactFrechet [T2Space X] (B : CountableWeakBase X) :
    (∀ C : WeakBase X, KNetwork C) ↔ CompactFrechet X := by
  constructor
  · intro h K hK A hAK x _ hx
    by_contra hseq
    obtain ⟨C,hC⟩ := nonFrechet_bad_base B K A hK hAK x hx hseq
    exact hC (h C.toWeakBase)
  · intro h C
    exact compactFrechet_kNetwork h C

/-- P92: finite boundary fiber compression. The quotient condition is stated
as its defining open-preimage equivalence, not as a desired weak-base property. -/
def boundaryFiber {Y : Type v} (f : X → Y) (y : Y) : Set X :=
  f ⁻¹' {y} \ interior (f ⁻¹' {y})

def quotientWeakBase {Y : Type v} [TopologicalSpace Y]
    (B : CountableWeakBase X) (f : X → Y)
    (hq : ∀ U : Set Y, IsOpen U ↔ IsOpen (f ⁻¹' U))
    (hfinite : ∀ y, (boundaryFiber f y).Finite) : CountableWeakBase Y where
  sets y n := {y} ∪ ⋃ x : boundaryFiber f y, f '' (B.sets x n)
  center _ _ := Or.inl rfl
  mono := by
    intro y n m hnm z hz
    rcases hz with hz | hz
    · exact Or.inl hz
    · obtain ⟨x,hx⟩ := mem_iUnion.mp hz
      obtain ⟨w,hw,rfl⟩ := hx
      exact Or.inr (mem_iUnion.mpr ⟨x,⟨w,B.mono x hnm hw,rfl⟩⟩)
  open_iff := by
    classical
    intro U
    constructor
    · intro hU y hy
      have hN : ∀ x : boundaryFiber f y, ∃ n, B.sets x n ⊆ f ⁻¹' U := by
        intro x
        have hx : f x = y := x.property.1
        exact (B.open_iff _).mp ((hq U).mp hU) x (by change f x ∈ U; rwa [hx])
      choose N hN using hN
      letI : Fintype (boundaryFiber f y) := (hfinite y).fintype
      refine ⟨Finset.univ.sup N,?_⟩
      intro z hz
      rcases hz with hz | hz
      · have he : z = y := hz
        simpa [he] using hy
      · obtain ⟨x,hx⟩ := mem_iUnion.mp hz
        obtain ⟨w,hw,rfl⟩ := hx
        exact hN x (B.mono x (Finset.le_sup (f := N) (Finset.mem_univ x)) hw)
    · intro hU
      apply (hq U).mpr
      apply (B.open_iff _).mpr
      intro x hx
      let y := f x
      by_cases hi : x ∈ interior (f ⁻¹' {y})
      · obtain ⟨n,hn⟩ := (B.open_iff _).mp isOpen_interior x hi
        refine ⟨n,?_⟩
        intro z hz
        have hzF : z ∈ f ⁻¹' ({y} : Set Y) := interior_subset (hn hz)
        have he : f z = y := hzF
        change f z ∈ U
        rw [he]
        exact hx
      · have hxy : x ∈ boundaryFiber f y := ⟨rfl,hi⟩
        obtain ⟨n,hn⟩ := hU y hx
        refine ⟨n,?_⟩
        intro z hz
        exact hn (Or.inr (mem_iUnion.mpr ⟨⟨x,hxy⟩,⟨z,hz,rfl⟩⟩))

#print axioms weakset_sequential
#print axioms countable_test_of_no_sequence
#print axioms compactFrechet_kNetwork
#print axioms nonFrechet_bad_base
#print axioms all_weak_bases_iff_compactFrechet
#print axioms quotientWeakBase
end WeakBaseTransfer
