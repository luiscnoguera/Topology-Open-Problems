import Mathlib

/-! Abstract finite-trace allocation; the combinatorial mechanism in
Tsaban, A solution of the D-space Problem (2026), Lemma 2.2.
Only this auxiliary lemma is formalized, not the diamond construction. -/
namespace DisjointTraces
open Set
set_option autoImplicit false
set_option warningAsError true
universe u
variable {A : Type u} [DecidableEq A]

/- Each task offers arbitrarily late pairwise disjoint finite blocks,
all avoiding a prescribed protected set. -/
omit [DecidableEq A] in
theorem fresh_block (F : ℕ → Finset A)
    (hd : ∀ i j : ℕ, i ≠ j → Disjoint (F i) (F j))
    (K : Finset A) : ∃ n, Disjoint (F n) K := by
  classical
  by_contra h
  push_neg at h
  have hw (n : ℕ) : ∃ x : K, x.val ∈ F n := by
    by_contra hn
    apply h n
    apply Finset.disjoint_left.mpr
    intro x hx hxK
    exact hn ⟨⟨x,hxK⟩,hx⟩
  choose f hf using hw
  have hi : Function.Injective f := by
    intro i j he
    by_contra hn
    exact Finset.disjoint_left.mp (hd i j hn) (hf i) (by rw [he]; exact hf j)
  haveI : Finite ℕ := Finite.of_injective f hi
  exact not_finite ℕ

/-- Scheduling can be arbitrary; every request receives a block and
the selected blocks are pairwise disjoint. -/
theorem allocate (F : ℕ → ℕ → Finset A)
    (hd : ∀ r i j : ℕ, i ≠ j → Disjoint (F r i) (F r j))
    (request : ℕ → ℕ) :
    ∃ g : ℕ → ℕ, ∀ i j : ℕ, i < j →
      Disjoint (F (request i) (g i)) (F (request j) (g j)) := by
  classical
  let pick (n : ℕ) (K : Finset A) := Classical.choose (fresh_block (F (request n)) (hd _) K)
  have hp (n : ℕ) (K : Finset A) : Disjoint (F (request n) (pick n K)) K :=
    Classical.choose_spec (fresh_block (F (request n)) (hd _) K)
  let K : ℕ → Finset A := Nat.rec ∅ (fun n s => s ∪ F (request n) (pick n s))
  let g : ℕ → ℕ := fun n => pick n (K n)
  have hK (n : ℕ) : K (n+1) = K n ∪ F (request n) (g n) := rfl
  have hs (i j : ℕ) (hij : i < j) : F (request i) (g i) ⊆ K j := by
    induction j with
    | zero => omega
    | succ j ih =>
      rw [hK]
      by_cases he : i=j
      · subst i
        exact Finset.subset_union_right
      · exact (ih (by omega)).trans Finset.subset_union_left
  refine ⟨g,?_⟩
  intro i j hij
  exact (hp j (K j)).symm.mono_left (hs i j hij)

/-- A single global subset realizes every prescribed trace on its
allocated block, while containing the protected set I. -/
theorem realize_traces (F : ℕ → ℕ → Finset A)
    (hd : ∀ r i j : ℕ, i ≠ j → Disjoint (F r i) (F r j))
    (I : Set A) (hI : ∀ r m, Disjoint (↑(F r m) : Set A) I)
    (request : ℕ → ℕ) (pattern : ℕ → ℕ → Set A) :
    ∃ g : ℕ → ℕ, ∃ X : Set A, I ⊆ X ∧
      ∀ n, X ∩ (↑(F (request n) (g n)) : Set A) =
        pattern n (g n) ∩ (↑(F (request n) (g n)) : Set A) := by
  obtain ⟨g,hg⟩ := allocate F hd request
  let S (n : ℕ) : Set A := ↑(F (request n) (g n))
  let X := I ∪ ⋃ n : ℕ, pattern n (g n) ∩ S n
  refine ⟨g,X,subset_union_left,?_⟩
  intro n
  ext x
  constructor
  · rintro ⟨hx,hxn⟩
    refine ⟨?_,hxn⟩
    rcases hx with hx | hx
    · exact False.elim (Set.disjoint_left.mp (hI (request n) (g n)) hxn hx)
    · obtain ⟨m,hm⟩ := mem_iUnion.mp hx
      by_cases he : m=n
      · subst m
        exact hm.1
      · exfalso
        rcases lt_or_gt_of_ne he with h | h
        · exact Finset.disjoint_left.mp (hg m n h) hm.2 hxn
        · exact Finset.disjoint_left.mp (hg n m h) hxn hm.2
  · rintro ⟨hp',hx⟩
    exact ⟨Or.inr (mem_iUnion.mpr ⟨n,hp',hx⟩),hx⟩

#print axioms fresh_block
#print axioms allocate
#print axioms realize_traces
end DisjointTraces


/-! The universal fiber observation lifts finite covering kernels.
This is the perfect-preimage theorem for D-spaces, not the general D problem. -/
namespace FiberKernel
open Set
set_option autoImplicit false
set_option warningAsError true
universe u v
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

def LocalKernel {Z : Type*} [TopologicalSpace Z] (D : Set Z) : Prop :=
  ∀ x : Z, ∃ U : Set Z, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ D, y ∈ U → y = x

def DProperty (Z : Type*) [TopologicalSpace Z] : Prop :=
  ∀ N : Z → Set Z, (∀ z, IsOpen (N z)) → (∀ z, z ∈ N z) →
    ∃ D : Set Z, LocalKernel D ∧ ∀ z, ∃ d ∈ D, z ∈ N d

theorem kernel_closed {Z : Type*} [TopologicalSpace Z] {D : Set Z}
    (h : LocalKernel D) : IsClosed D := by
  rw [← isOpen_compl_iff]
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨U,hU,hxU,hu⟩ := h x
  apply Filter.mem_of_superset (hU.mem_nhds hxU)
  intro y hy hyD
  exact hx (hu y hyD hy ▸ hyD)

/-- For a closed projection, the universal observation of an open set
is open. No surjectivity or compactness is required here. -/
theorem universal_observation_open (p : X → Y) (hp : IsClosedMap p)
    (O : Set X) (hO : IsOpen O) :
    IsOpen {y : Y | p ⁻¹' {y} ⊆ O} := by
  have he : {y : Y | p ⁻¹' {y} ⊆ O} = (p '' Oᶜ)ᶜ := by
    ext y
    constructor
    · intro hy hbad
      obtain ⟨x,hx,hxy⟩ := hbad
      exact hx (hy (show x ∈ p ⁻¹' {y} from hxy))
    · intro hy x hx
      by_contra hn
      exact hy ⟨x,hn,hx⟩
  rw [he]
  exact (hp _ hO.isClosed_compl).isOpen_compl

/-- Perfect preimages of D-spaces are D-spaces. The finite-batch
construction is the same compact certificate used in sigma-compactness
and the P20 residual-cover extraction. -/
theorem D_of_perfect [T1Space X] (p : X → Y) (hc : Continuous p)
    (hp : IsClosedMap p) (hf : ∀ y : Y, IsCompact (p ⁻¹' {y}))
    (hD : DProperty Y) : DProperty X := by
  classical
  intro N hN hself
  have hw (y : Y) : ∃ F : Finset X,
      (∀ x ∈ F, p x = y) ∧ p ⁻¹' {y} ⊆ ⋃ x ∈ F, N x := by
    let Z := {x : X // p x = y}
    have hcov : p ⁻¹' {y} ⊆ ⋃ z : Z, N z.val := by
      intro x hx
      exact mem_iUnion.mpr ⟨⟨x,hx⟩,hself x⟩
    obtain ⟨t,ht⟩ := (hf y).elim_finite_subcover
      (fun z : Z => N z.val) (fun z => hN z.val) hcov
    refine ⟨t.image Subtype.val,?_,?_⟩
    · intro x hx
      obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hx
      exact z.property
    · intro x hx
      obtain ⟨z,hz⟩ := mem_iUnion.mp (ht hx)
      obtain ⟨hzt,hxz⟩ := mem_iUnion.mp hz
      exact mem_iUnion.mpr ⟨z.val,mem_iUnion.mpr
        ⟨Finset.mem_image.mpr ⟨z,hzt,rfl⟩,hxz⟩⟩
  choose F hF hcov using hw
  let O : Y → Set X := fun y => ⋃ x ∈ F y, N x
  let V : Y → Set Y := fun y => {z | p ⁻¹' {z} ⊆ O y}
  have hV (y : Y) : IsOpen (V y) :=
    universal_observation_open p hp (O y)
      (isOpen_iUnion fun x => isOpen_iUnion fun _ => hN x)
  obtain ⟨E,hE,hcover⟩ := hD V hV hcov
  let D : Set X := {x | ∃ y ∈ E, x ∈ F y}
  refine ⟨D,?_,?_⟩
  · intro x
    obtain ⟨W,hW,hxW,honly⟩ := hE (p x)
    let A : Set X := (↑(F (p x)) : Set X) \ {x}
    have hA : A.Finite := (F (p x)).finite_toSet.subset (fun _ h => h.1)
    refine ⟨p ⁻¹' W \ A,(hW.preimage hc).sdiff hA.isClosed,⟨hxW,?_⟩,?_⟩
    · intro hxA
      exact hxA.2 rfl
    · intro z hz hzU
      obtain ⟨y,hyE,hzF⟩ := hz
      have he : y = p x := honly y hyE (hF y z hzF ▸ hzU.1)
      subst y
      by_contra hn
      exact hzU.2 ⟨hzF,hn⟩
  · intro x
    obtain ⟨y,hyE,hyV⟩ := hcover (p x)
    have hxO : x ∈ O y := hyV (show x ∈ p ⁻¹' {p x} from rfl)
    obtain ⟨z,hz⟩ := mem_iUnion.mp hxO
    obtain ⟨hzF,hxz⟩ := mem_iUnion.mp hz
    exact ⟨z,⟨y,hyE,hzF⟩,hxz⟩

#print axioms kernel_closed
#print axioms universal_observation_open
#print axioms D_of_perfect
end FiberKernel


namespace FiberKernel
open Set Topology
set_option autoImplicit false
set_option warningAsError true
universe u v
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- Every subset of a closed discrete kernel is itself a kernel. -/
theorem kernel_mono {D E : Set X} (hD : LocalKernel D) (h : E⊆D) :
    LocalKernel E := by
  intro x
  obtain ⟨U,hU,hxU,honly⟩ := hD x
  exact ⟨U,hU,hxU,fun y hy hyU => honly y (h hy) hyU⟩

/-- A closed map takes closed discrete kernels to closed discrete
kernels, even without compact fibers or continuity. -/
theorem kernel_closed_image (p : X → Y) (hp : IsClosedMap p)
    {D : Set X} (hD : LocalKernel D) : LocalKernel (p '' D) := by
  intro y
  let E : Set X := D \ p ⁻¹' {y}
  have hE : IsClosed E := kernel_closed (kernel_mono hD (fun _ h => h.1))
  refine ⟨(p '' E)ᶜ,(hp _ hE).isOpen_compl,?_,?_⟩
  · rintro ⟨x,hx,hxy⟩
    exact hx.2 hxy
  · rintro z ⟨x,hx,rfl⟩ hz
    by_cases hxy : p x = y
    · exact hxy
    · exact False.elim (hz ⟨x,⟨hx,hxy⟩,rfl⟩)

/-- D-spaces descend along continuous closed surjections. Compact
fibers are not needed for this direction. -/
theorem D_closed_image (p : X → Y) (hc : Continuous p)
    (hp : IsClosedMap p) (hs : Function.Surjective p)
    (hD : DProperty X) : DProperty Y := by
  intro N hN hself
  obtain ⟨D,hDK,hcov⟩ := hD (fun x => p ⁻¹' N (p x))
    (fun x => (hN (p x)).preimage hc) (fun x => hself (p x))
  refine ⟨p '' D,kernel_closed_image p hp hDK,?_⟩
  intro y
  obtain ⟨x,rfl⟩ := hs y
  obtain ⟨d,hd,hxd⟩ := hcov x
  exact ⟨p d,⟨d,hd,rfl⟩,hxd⟩

/-- The earlier perfect-preimage theorem and closed-image descent
combine to an exact equivalence. -/
theorem D_perfect_iff [T1Space X] (p : X → Y) (hc : Continuous p)
    (hp : IsClosedMap p) (hs : Function.Surjective p)
    (hf : ∀ y, IsCompact (p ⁻¹' {y})) :
    DProperty X ↔ DProperty Y :=
  ⟨D_closed_image p hc hp hs,D_of_perfect p hc hp hf⟩

/-- A closed subspace of a D-space is D. This formulation exposes
the trace constraint instead of assuming a separate inheritance axiom. -/
theorem D_closedEmbedding (f : Y → X) (hf : IsClosedEmbedding f)
    (hD : DProperty X) : DProperty Y := by
  classical
  intro N hN hself
  have hw (y : Y) : ∃ V : Set X, IsOpen V ∧ f ⁻¹' V=N y :=
    hf.isEmbedding.isInducing.isOpen_iff.mp (hN y)
  choose V hV he using hw
  let A := range f
  let M (x : X) : Set X := if hx : x∈A then V (Classical.choose hx) else Aᶜ
  have hM (x : X) : IsOpen (M x) := by
    unfold M
    split_ifs with hx
    · exact hV _
    · exact hf.isClosed_range.isOpen_compl
  have hMx (x : X) : x∈M x := by
    unfold M
    split_ifs with hx
    · have hh := Classical.choose_spec hx
      have hmem : Classical.choose hx ∈ f ⁻¹' V (Classical.choose hx) := by
        rw [he]
        exact hself _
      change f (Classical.choose hx) ∈ V (Classical.choose hx) at hmem
      exact Eq.mp (congrArg (fun t : X => t ∈ V (Classical.choose hx)) hh) hmem
    · exact hx
  obtain ⟨D,hDK,hcov⟩ := hD M hM hMx
  refine ⟨f ⁻¹' D,?_,?_⟩
  · intro y
    obtain ⟨U,hU,hyU,honly⟩ := hDK (f y)
    exact ⟨f ⁻¹' U,hU.preimage hf.continuous,hyU,
      fun z hz hzU => hf.injective (honly (f z) hz hzU)⟩
  · intro y
    obtain ⟨d,hd,hy⟩ := hcov (f y)
    by_cases hda : d∈A
    · let z := Classical.choose hda
      have hz : f z=d := Classical.choose_spec hda
      refine ⟨z,?_,?_⟩
      · change f z∈D
        rw [hz]
        exact hd
      · rw [show N z=f ⁻¹' V z from (he z).symm]
        simpa [M,hda,z] using hy
    · have hy' : f y∈Aᶜ := by simpa [M,hda] using hy
      exact False.elim (hy' ⟨y,rfl⟩)

#print axioms kernel_mono
#print axioms kernel_closed_image
#print axioms D_closed_image
#print axioms D_perfect_iff
#print axioms D_closedEmbedding
end FiberKernel


/-! D-kernels and star-kernels share the same closed-discrete
certificate, but have different incidence relations. -/
namespace FiberKernel
open Set Topology
set_option autoImplicit false
set_option warningAsError true
universe u v
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

def StarCovers {Z : Type*} (U : Set (Set Z)) (D : Set Z) : Prop :=
  ∀ x : Z, ∃ O∈U, x∈O ∧ (O∩D).Nonempty

def OpenCover {Z : Type*} [TopologicalSpace Z] (U : Set (Set Z)) : Prop :=
  (∀ O∈U, IsOpen O) ∧ ∀ x : Z, ∃ O∈U, x∈O

def StarCountable (Z : Type*) [TopologicalSpace Z] : Prop :=
  ∀ U : Set (Set Z), OpenCover U →
    ∃ D : Set Z, D.Countable ∧ StarCovers U D

def DiscreteStarCountable (Z : Type*) [TopologicalSpace Z] : Prop :=
  ∀ U : Set (Set Z), OpenCover U →
    ∃ D : Set Z, D.Countable ∧ LocalKernel D ∧ StarCovers U D

def PropertyA (Z : Type*) [TopologicalSpace Z] : Prop :=
  ∀ U : Set (Set Z), OpenCover U →
    ∀ D : Set Z, Dense D →
    ∃ E⊆D, LocalKernel E ∧ StarCovers U E

def CountableExtent (Z : Type*) [TopologicalSpace Z] : Prop :=
  ∀ D : Set Z, LocalKernel D → D.Countable

theorem discreteStar_to_star (h : DiscreteStarCountable X) : StarCountable X := by
  intro U hU
  obtain ⟨D,hDc,_,hcov⟩ := h U hU
  exact ⟨D,hDc,hcov⟩

theorem propertyA_countable_dense (h : PropertyA X)
    (D : Set X) (hD : Dense D) (hc : D.Countable) :
    DiscreteStarCountable X := by
  intro U hU
  obtain ⟨E,hE,hK,hcov⟩ := h U hU D hD
  exact ⟨E,hc.mono hE,hK,hcov⟩

/-- For (a)-spaces of countable extent the dense-set selection may
always be countable, independently of separability. -/
theorem propertyA_countable_extent (h : PropertyA X) (he : CountableExtent X)
    (U : Set (Set X)) (hU : OpenCover U) (D : Set X) (hD : Dense D) :
    ∃ E⊆D, E.Countable ∧ LocalKernel E ∧ StarCovers U E := by
  obtain ⟨E,hED,hK,hcov⟩ := h U hU D hD
  exact ⟨E,hED,he E hK,hK,hcov⟩

/-- D-space with countable extent gives countable genuine subcovers,
a stronger conclusion than countable star domination. -/
theorem D_countable_extent_lindelof (h : DProperty X) (he : CountableExtent X)
    (U : Set (Set X)) (hU : OpenCover U) :
    ∃ V⊆U, V.Countable ∧ ∀ x : X, ∃ O∈V, x∈O := by
  classical
  choose N hN hxN using hU.2
  obtain ⟨D,hK,hcov⟩ := h N (fun x => hU.1 _ (hN x)) hxN
  refine ⟨N '' D,?_,(he D hK).image _,?_⟩
  · rintro O ⟨x,_,rfl⟩
    exact hN x
  · intro x
    obtain ⟨d,hd,hxd⟩ := hcov x
    exact ⟨N d,⟨d,hd,rfl⟩,hxd⟩

/-- An arbitrary closed discrete set with disjoint open expansion
in a star-Lindelof space is countable. This explains why the
large-extent examples must fail collectionwise Hausdorffness. -/
theorem star_disjoint_expansion_countable (h : StarCountable X)
    (D : Set X) (hD : LocalKernel D) (V : D → Set X)
    (hV : ∀ d, IsOpen (V d))
    (hx : ∀ d, d.val∈V d)
    (hd : ∀ d e : D, d≠e → Disjoint (V d) (V e)) :
    D.Countable := by
  classical
  let U := insert Dᶜ (range V)
  have hU : OpenCover U := by
    constructor
    · intro O hO
      rcases mem_insert_iff.mp hO with he | ⟨d,rfl⟩
      · rw [he]
        exact (kernel_closed hD).isOpen_compl
      · exact hV d
    · intro x
      by_cases hxD : x∈D
      · exact ⟨V ⟨x,hxD⟩,mem_insert_of_mem _ ⟨⟨x,hxD⟩,rfl⟩,hx ⟨x,hxD⟩⟩
      · exact ⟨Dᶜ,mem_insert _ _,hxD⟩
  obtain ⟨E,hE,hcov⟩ := h U hU
  have hw (d : D) : ∃ z : E, z.val∈V d := by
    obtain ⟨O,hO,hdO,z,hzO,hzE⟩ := hcov d.val
    rcases mem_insert_iff.mp hO with he | ⟨e,rfl⟩
    · have hh : d.val ∈ Dᶜ := he ▸ hdO
      exact False.elim (hh d.property)
    · have he : d=e := by
        by_cases heq : d = e
        · exact heq
        · exact False.elim (Set.disjoint_left.mp (hd d e heq) (hx d) hdO)
      exact ⟨⟨z,hzE⟩,he.symm ▸ hzO⟩
  choose g hg using hw
  have hinj : Function.Injective g := by
    intro d e he
    by_cases heq : d = e
    · exact heq
    · exact False.elim (Set.disjoint_left.mp (hd d e heq) (hg d) (he.symm ▸ hg e))
  letI : Countable E := hE.to_subtype
  letI : Countable D := hinj.countable
  exact Set.to_countable D

/-- A closed continuous surjection preserves the discrete version
of star-Lindelofness. No compact-fiber hypothesis is needed. -/
theorem discreteStar_closed_image (p : X → Y) (hc : Continuous p)
    (hp : IsClosedMap p) (hs : Function.Surjective p)
    (h : DiscreteStarCountable X) : DiscreteStarCountable Y := by
  intro U hU
  let V : Set (Set X) := (fun O : Set Y => p ⁻¹' O) '' U
  have hV : OpenCover V := by
    constructor
    · rintro O ⟨P,hP,rfl⟩
      exact (hU.1 P hP).preimage hc
    · intro x
      obtain ⟨P,hP,hx⟩ := hU.2 (p x)
      exact ⟨p ⁻¹' P,⟨P,hP,rfl⟩,hx⟩
  obtain ⟨D,hDc,hK,hcov⟩ := h V hV
  refine ⟨p '' D,hDc.image _,kernel_closed_image p hp hK,?_⟩
  intro y
  obtain ⟨x,rfl⟩ := hs y
  obtain ⟨O,⟨P,hP,rfl⟩,hx,z,hz,hzD⟩ := hcov x
  exact ⟨P,hP,hx,p z,hz,⟨z,hzD,rfl⟩⟩

/-- Property (a) descends along closed continuous surjections that
lift dense sets densely. Quasi-openness suffices by FiberObservation. -/
theorem propertyA_closed_image (p : X → Y) (hc : Continuous p)
    (hp : IsClosedMap p) (hs : Function.Surjective p)
    (hlift : ∀ D : Set Y, Dense D → Dense (p ⁻¹' D))
    (h : PropertyA X) : PropertyA Y := by
  intro U hU D hD
  let V : Set (Set X) := (fun O : Set Y => p ⁻¹' O) '' U
  have hV : OpenCover V := by
    constructor
    · rintro O ⟨P,hP,rfl⟩
      exact (hU.1 P hP).preimage hc
    · intro x
      obtain ⟨P,hP,hx⟩ := hU.2 (p x)
      exact ⟨p ⁻¹' P,⟨P,hP,rfl⟩,hx⟩
  obtain ⟨E,hED,hK,hcov⟩ := h V hV (p ⁻¹' D) (hlift D hD)
  refine ⟨p '' E,?_,kernel_closed_image p hp hK,?_⟩
  · rintro y ⟨x,hx,rfl⟩
    exact hED hx
  · intro y
    obtain ⟨x,rfl⟩ := hs y
    obtain ⟨O,⟨P,hP,rfl⟩,hx,z,hz,hzE⟩ := hcov x
    exact ⟨P,hP,hx,p z,hz,⟨z,hzE,rfl⟩⟩

#print axioms discreteStar_to_star
#print axioms propertyA_countable_dense
#print axioms propertyA_countable_extent
#print axioms D_countable_extent_lindelof
#print axioms star_disjoint_expansion_countable
#print axioms discreteStar_closed_image
#print axioms propertyA_closed_image
end FiberKernel


namespace FiberKernel
open Set Topology
set_option autoImplicit false
set_option warningAsError true
universe u v
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

theorem star_of_countable_dense (D : Set X) (hc : D.Countable)
    (hd : Dense D) : StarCountable X := by
  intro U hU
  refine ⟨D,hc,?_⟩
  intro x
  obtain ⟨O,hO,hx⟩ := hU.2 x
  obtain ⟨z,hzO,hzD⟩ := mem_closure_iff.mp (hd x) O (hU.1 O hO) hx
  exact ⟨O,hO,hx,z,hzO,hzD⟩

/-- A dense countable set remains dense in every intermediate
subspace. This is the carrier form of the extension construction. -/
theorem countable_dense_intermediate (S D : Set X)
    (hd : Dense D) (hc : D.Countable) (hsub : D⊆S) :
    ∃ E : Set S, E.Countable ∧ Dense E := by
  let E : Set S := Subtype.val ⁻¹' D
  have hE : E.Countable := by
    let g : E → D := fun x => ⟨x.val.val,x.property⟩
    letI : Countable D := hc.to_subtype
    have hg : Function.Injective g := by
      intro x y he
      have he' : x.val.val=y.val.val := congrArg (fun z : D => z.val) he
      exact Subtype.ext (Subtype.ext he')
    letI : Countable E := hg.countable
    exact Set.to_countable E
  refine ⟨E,hE,?_⟩
  intro x
  apply mem_closure_iff.mpr
  intro U hU hx
  obtain ⟨V,hV,he⟩ := isOpen_induced_iff.mp hU
  have hxV : x.val∈V := by
    rw [← he] at hx
    exact hx
  obtain ⟨z,hzV,hzD⟩ := mem_closure_iff.mp (hd x.val) V hV hxV
  refine ⟨⟨z,hsub hzD⟩,?_,hzD⟩
  rw [← he]
  exact hzV

/-- Keep a prescribed trace on a closed horizontal slice and all
points of its complement. A countable dense product carrier avoiding
the slice makes the resulting extension star-Lindelof. -/
def SliceExtension (A : Set X) (t : Y) : Set (X × Y) :=
  {z | z.2 ≠ t ∨ z.1∈A}

theorem slice_extension_star (A : Set X) (t : Y)
    (D : Set X) (E : Set Y) (hcD : D.Countable) (hcE : E.Countable)
    (hdD : Dense D) (hdE : Dense E) (ht : t∉E) :
    StarCountable (SliceExtension A t) := by
  have hsub : D ×ˢ E ⊆ SliceExtension A t := by
    intro z hz
    exact Or.inl (fun h => ht (h ▸ hz.2))
  obtain ⟨F,hF,hFd⟩ := countable_dense_intermediate _ _ (hdD.prod hdE)
    (hcD.prod hcE) hsub
  exact star_of_countable_dense F hF hFd

def sliceInclusion (A : Set X) (t : Y) (a : A) : SliceExtension A t :=
  ⟨(a.val,t),Or.inr a.property⟩

theorem slice_inclusion_closed [T1Space Y] (A : Set X) (t : Y) :
    IsClosed (range (sliceInclusion A t)) := by
  have he : range (sliceInclusion A t) =
      (fun z : SliceExtension A t => z.val.2) ⁻¹' {t} := by
    ext z
    constructor
    · rintro ⟨a,rfl⟩
      exact rfl
    · intro hz
      have ht : z.val.2=t := hz
      have hA : z.val.1∈A := z.property.resolve_left (fun h => h ht)
      exact ⟨⟨z.val.1,hA⟩,Subtype.ext (Prod.ext rfl ht.symm)⟩
  rw [he]
  exact isClosed_singleton.preimage (continuous_snd.comp continuous_subtype_val)

theorem slice_inclusion_embedding (A : Set X) (t : Y) :
    IsEmbedding (sliceInclusion A t) := by
  have hc : Continuous (sliceInclusion A t) := by
    exact (continuous_subtype_val.prodMk continuous_const).subtype_mk _
  have hp : Continuous (fun z : SliceExtension A t => z.val.1) :=
    continuous_fst.comp continuous_subtype_val
  exact IsEmbedding.of_comp hc hp (show IsEmbedding (Subtype.val : A → X) from IsEmbedding.subtypeVal)

#print axioms star_of_countable_dense
#print axioms countable_dense_intermediate
#print axioms slice_extension_star
#print axioms slice_inclusion_closed
#print axioms slice_inclusion_embedding
end FiberKernel


namespace FiberKernel
open Set Topology
set_option autoImplicit false
set_option warningAsError true
universe u
variable {X : Type u} [TopologicalSpace X]

/-- An independent family of centers has at most one center in
every element of the given cover. -/
def Independent (U : Set (Set X)) (D : Set X) : Prop :=
  ∀ O∈U, ∀ x∈D, ∀ y∈D, x∈O → y∈O → x=y

omit [TopologicalSpace X] in
/-- Maximal independent certificates are dominating. This is a
Zorn compression principle independent of the topology of the cover. -/
theorem independent_dominating (U : Set (Set X))
    (hcover : ∀ x : X, ∃ O∈U, x∈O) :
    ∃ D : Set X, Independent U D ∧ StarCovers U D := by
  classical
  let S : Set (Set X) := {D | Independent U D}
  have hchain : ∀ C ⊆ S, IsChain (fun a b : Set X => a⊆b) C →
      ∃ B∈S, ∀ A∈C, A⊆B := by
    intro C hC hch
    refine ⟨⋃₀ C,?_,fun A hA => subset_sUnion_of_mem hA⟩
    intro O hO x hx y hy hxO hyO
    obtain ⟨A,hA,hxA⟩ := mem_sUnion.mp hx
    obtain ⟨B,hB,hyB⟩ := mem_sUnion.mp hy
    by_cases he : A=B
    · exact (hC hA) O hO x hxA y (he.symm ▸ hyB) hxO hyO
    · rcases hch hA hB he with hab | hba
      · exact (hC hB) O hO x (hab hxA) y hyB hxO hyO
      · exact (hC hA) O hO x hxA y (hba hyB) hxO hyO
  obtain ⟨D,hD⟩ := zorn_subset S hchain
  refine ⟨D,hD.1,?_⟩
  intro x
  by_contra hn
  have hxD : x∉D := by
    intro hx
    obtain ⟨O,hO,hxO⟩ := hcover x
    exact hn ⟨O,hO,hxO,x,hxO,hx⟩
  have hI : insert x D ∈ S := by
    intro O hO a ha b hb haO hbO
    rcases mem_insert_iff.mp ha with hea | ha
    · rcases mem_insert_iff.mp hb with heb | hb
      · exact hea.trans heb.symm
      · exact False.elim (hn ⟨O,hO,hea ▸ haO,b,hbO,hb⟩)
    · rcases mem_insert_iff.mp hb with heb | hb
      · exact False.elim (hn ⟨O,hO,heb ▸ hbO,a,haO,ha⟩)
      · exact hD.1 O hO a ha b hb haO hbO
  have hback : insert x D ⊆ D := hD.2 hI (subset_insert _ _)
  exact hxD (hback (mem_insert _ _))

theorem independent_kernel [T1Space X] (U : Set (Set X)) (hU : OpenCover U)
    (D : Set X) (hD : Independent U D) : LocalKernel D := by
  intro x
  obtain ⟨O,hO,hxO⟩ := hU.2 x
  by_cases hxD : x∈D
  · exact ⟨O,hU.1 O hO,hxO,fun y hy hyO => hD O hO y hy x hxD hyO hxO⟩
  · by_cases h : (O∩D).Nonempty
    · obtain ⟨d,hdO,hdD⟩ := h
      refine ⟨O \ {d},(hU.1 O hO).sdiff isClosed_singleton,⟨hxO,?_⟩,?_⟩
      · intro he
        have he' : x=d := he
        exact hxD (he'.symm ▸ hdD)
      · intro y hy hyO
        exact False.elim (hyO.2 (hD O hO y hy d hdD hyO.1 hdO))
    · exact ⟨O,hU.1 O hO,hxO,fun y hy hyO => False.elim (h ⟨y,hyO,hy⟩)⟩

/-- Countable extent alone already gives countable closed discrete
star kernels. No property (a), separability or compactness is needed. -/
theorem extent_discreteStar [T1Space X] (h : CountableExtent X) :
    DiscreteStarCountable X := by
  intro U hU
  obtain ⟨D,hD,hcov⟩ := independent_dominating U hU.2
  have hK := independent_kernel U hU D hD
  exact ⟨D,h D hK,hK,hcov⟩

#print axioms independent_dominating
#print axioms independent_kernel
#print axioms extent_discreteStar
end FiberKernel


namespace FiberKernel
open Set Topology
set_option autoImplicit false
set_option warningAsError true
universe u v
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- The precise relative requirement for a star-Lindelof extension:
the cover need only cover A, but centers may lie anywhere in X. -/
def RelativeStar (A : Set X) : Prop :=
  ∀ U : Set (Set X), (∀ O∈U, IsOpen O) →
    (∀ x∈A, ∃ O∈U, x∈O) →
    ∃ D : Set X, D.Countable ∧
      ∀ x∈A, ∃ O∈U, x∈O ∧ (O∩D).Nonempty

/-- Any embedding of A as a closed subspace of a star-Lindelof
space gives the relative property in its ambient space. -/
theorem relativeStar_closed (A : Set X) (hA : IsClosed A)
    (hX : StarCountable X) : RelativeStar A := by
  intro U hU hcov
  let V := insert Aᶜ U
  have hV : OpenCover V := by
    constructor
    · intro O hO
      rcases mem_insert_iff.mp hO with he | h
      · rw [he]
        exact hA.isOpen_compl
      · exact hU O h
    · intro x
      by_cases hx : x∈A
      · obtain ⟨O,hO,hxO⟩ := hcov x hx
        exact ⟨O,mem_insert_of_mem _ hO,hxO⟩
      · exact ⟨Aᶜ,mem_insert _ _,hx⟩
  obtain ⟨D,hDc,hD⟩ := hX V hV
  refine ⟨D,hDc,?_⟩
  intro x hx
  obtain ⟨O,hO,hxO,hOD⟩ := hD x
  rcases mem_insert_iff.mp hO with he | hm
  · have hbad : x∈Aᶜ := he ▸ hxO
    exact False.elim (hbad hx)
  · exact ⟨O,hm,hxO,hOD⟩

/-- Relative star witnesses are preserved under continuous maps,
provided the target trace is the image of the original trace. -/
theorem relativeStar_image (p : X → Y) (hp : Continuous p)
    (A : Set X) (hA : RelativeStar A) : RelativeStar (p '' A) := by
  intro U hU hcov
  let V : Set (Set X) := (fun O : Set Y => p ⁻¹' O) '' U
  have hV : ∀ O∈V, IsOpen O := by
    rintro O ⟨P,hP,rfl⟩
    exact (hU P hP).preimage hp
  have hcover : ∀ x∈A, ∃ O∈V, x∈O := by
    intro x hx
    obtain ⟨O,hO,hxO⟩ := hcov (p x) ⟨x,hx,rfl⟩
    exact ⟨p ⁻¹' O,⟨O,hO,rfl⟩,hxO⟩
  obtain ⟨D,hDc,hD⟩ := hA V hV hcover
  refine ⟨p '' D,hDc.image _,?_⟩
  rintro y ⟨x,hx,rfl⟩
  obtain ⟨O,⟨P,hP,rfl⟩,hxO,z,hz,hzD⟩ := hD x hx
  exact ⟨P,hP,hxO,p z,hz,⟨z,hzD,rfl⟩⟩

theorem relativeStar_slice_necessary [T1Space Y] (A : Set X) (t : Y)
    (h : StarCountable (SliceExtension A t)) : RelativeStar A := by
  have hR := relativeStar_closed (range (sliceInclusion A t))
    (slice_inclusion_closed A t) h
  have hI := relativeStar_image
    (fun z : SliceExtension A t => z.val.1)
    (continuous_fst.comp continuous_subtype_val) _ hR
  have he : (fun z : SliceExtension A t => z.val.1) ''
      range (sliceInclusion A t) = A := by
    ext x
    constructor
    · rintro ⟨z,⟨a,rfl⟩,rfl⟩
      exact a.property
    · intro hx
      exact ⟨sliceInclusion A t ⟨x,hx⟩,⟨⟨x,hx⟩,rfl⟩,rfl⟩
  rw [he] at hI
  exact hI

/-- Any compact trace admits finite many point witnesses for any
ambient open cover, even if the chosen centers need not be in the
trace. -/
theorem compact_trace_star (K : Set X) (hK : IsCompact K)
    (U : Set (Set X)) (hU : OpenCover U) :
    ∃ D : Set X, D.Finite ∧
      ∀ x∈K, ∃ O∈U, x∈O ∧ (O∩D).Nonempty := by
  classical
  have hcov : K ⊆ ⋃ O : U, O.val := by
    intro x _
    obtain ⟨O,hO,hxO⟩ := hU.2 x
    exact mem_iUnion.mpr ⟨⟨O,hO⟩,hxO⟩
  obtain ⟨F,hF⟩ := hK.elim_finite_subcover
    (fun O : U => O.val) (fun O => hU.1 _ O.property) hcov
  have hw (O : {O : U // O∈F ∧ O.val.Nonempty}) : ∃ x, x∈O.val.val :=
    O.property.2
  choose d hd using hw
  let J := {O : U // O∈F ∧ O.val.Nonempty}
  letI : Finite J := Finite.of_injective
    (fun O : J => (⟨O.val,O.property.1⟩ : (↑F : Set U)))
    (fun a b h => Subtype.ext (congrArg (fun z : (↑F : Set U) => z.val) h))
  refine ⟨range d,Set.finite_range _,?_⟩
  intro x hx
  obtain ⟨O,hO⟩ := mem_iUnion.mp (hF hx)
  obtain ⟨hOF,hxO⟩ := mem_iUnion.mp hO
  let j : J := ⟨O,hOF,⟨x,hxO⟩⟩
  exact ⟨O.val,O.property,hxO,d j,hd j,⟨j,rfl⟩⟩

/-- Relative star selection and countably many compact remaining
traces suffice for a countable global star kernel. -/
theorem relativeStar_sigmaCompact_remainder (A : Set X) (hA : RelativeStar A)
    (K : ℕ → Set X) (hK : ∀ n, IsCompact (K n))
    (hcover : ∀ x : X, x∈A ∨ ∃ n, x∈K n) : StarCountable X := by
  classical
  intro U hU
  obtain ⟨D,hDc,hD⟩ := hA U hU.1 (fun x _ => hU.2 x)
  have hw (n : ℕ) := compact_trace_star (K n) (hK n) U hU
  choose E hE hEc using hw
  let F := D ∪ ⋃ n, E n
  refine ⟨F,hDc.union (Set.countable_iUnion (fun n => (hE n).countable)),?_⟩
  intro x
  rcases hcover x with hx | ⟨n,hx⟩
  · obtain ⟨O,hO,hxO,z,hz,hzD⟩ := hD x hx
    exact ⟨O,hO,hxO,z,hz,Or.inl hzD⟩
  · obtain ⟨O,hO,hxO,z,hz,hzE⟩ := hEc n x hx
    exact ⟨O,hO,hxO,z,hz,Or.inr (mem_iUnion.mpr ⟨n,hzE⟩)⟩

#print axioms relativeStar_closed
#print axioms relativeStar_image
#print axioms relativeStar_slice_necessary
#print axioms compact_trace_star
#print axioms relativeStar_sigmaCompact_remainder
end FiberKernel


namespace FiberKernel
open Set Topology
set_option autoImplicit false
set_option warningAsError true
universe u v
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- Relative star witnesses in the ambient X can be lifted to
a countable set in the off-slice layer, without assuming separability
of X. The distinguished point need only be non-isolated. -/
theorem relativeStar_slice_lift [Countable Y] (A : Set X) (t : Y)
    (ht : t∈closure ({t}ᶜ : Set Y)) (hA : RelativeStar A) :
    RelativeStar (range (sliceInclusion A t)) := by
  classical
  intro C hC hcov
  have hw (a : A) : ∃ O∈C, sliceInclusion A t a∈O := hcov _ ⟨a,rfl⟩
  choose O hOC hO using hw
  have hv (a : A) : ∃ U : Set (X × Y), IsOpen U ∧
      (Subtype.val : SliceExtension A t → X × Y) ⁻¹' U = O a :=
    isOpen_induced_iff.mp (hC _ (hOC a))
  choose W hW hEq using hv
  have hr (a : A) : ∃ U : Set X, ∃ V : Set Y,
      IsOpen U ∧ IsOpen V ∧ a.val∈U ∧ t∈V ∧ U ×ˢ V⊆W a := by
    have h : (a.val,t)∈W a := by
      change sliceInclusion A t a∈(Subtype.val : SliceExtension A t → X × Y) ⁻¹' W a
      rw [hEq]
      exact hO a
    exact isOpen_prod_iff.mp (hW a) a.val t h
  choose U V hU hV hxU htV hsub using hr
  have hcovU : ∀ x∈A, ∃ P∈range U, x∈P := fun x hx =>
    ⟨U ⟨x,hx⟩,⟨⟨x,hx⟩,rfl⟩,hxU ⟨x,hx⟩⟩
  have hOpenU : ∀ P∈range U, IsOpen P := by
    rintro P ⟨a,rfl⟩
    exact hU a
  obtain ⟨D,hDc,hD⟩ := hA (range U) hOpenU hcovU
  let E : Set (SliceExtension A t) :=
    (Subtype.val : SliceExtension A t → X × Y) ⁻¹' (D ×ˢ ({t}ᶜ : Set Y))
  have hEc : E.Countable := by
    have hP : (D ×ˢ ({t}ᶜ : Set Y)).Countable :=
      hDc.prod (Set.to_countable _)
    let g : E → (D ×ˢ ({t}ᶜ : Set Y)) := fun x => ⟨x.val.val,x.property⟩
    letI : Countable (D ×ˢ ({t}ᶜ : Set Y)) := hP.to_subtype
    have hi : Function.Injective g := by
      intro a b he
      have he' : a.val.val=b.val.val :=
        congrArg (fun z : (D ×ˢ ({t}ᶜ : Set Y)) => z.val) he
      exact Subtype.ext (Subtype.ext he')
    letI : Countable E := hi.countable
    exact Set.to_countable E
  refine ⟨E,hEc,?_⟩
  rintro x ⟨a,rfl⟩
  obtain ⟨P,⟨b,rfl⟩,haU,d,hdU,hdD⟩ := hD a.val a.property
  obtain ⟨s,hsV,hst⟩ := mem_closure_iff.mp ht (V b) (hV b) (htV b)
  let z : SliceExtension A t := ⟨(d,s),Or.inl hst⟩
  refine ⟨O b,hOC b,?_,z,?_,⟨hdD,hst⟩⟩
  · rw [← hEq]
    exact hsub b ⟨haU,htV b⟩
  · rw [← hEq]
    exact hsub b ⟨hdU,hsV⟩

/-- The exact criterion for the punctured compact-layer extension.
In particular the criterion no longer assumes a separable host. -/
theorem slice_extension_relative_iff [CompactSpace X] [Countable Y] [T1Space Y]
    (A : Set X) (t : Y) (ht : t∈closure ({t}ᶜ : Set Y)) :
    StarCountable (SliceExtension A t) ↔ RelativeStar A := by
  constructor
  · exact relativeStar_slice_necessary A t
  · intro hA
    classical
    letI : Nonempty Y := ⟨t⟩
    obtain ⟨s,hs⟩ := exists_surjective_nat Y
    let K (n : ℕ) : Set (SliceExtension A t) :=
      if h : s n≠t then range (fun x : X => (⟨(x,s n),Or.inl h⟩ : SliceExtension A t)) else ∅
    have hK (n : ℕ) : IsCompact (K n) := by
      unfold K
      split_ifs with h
      · have hc : Continuous (fun x : X => (⟨(x,s n),Or.inl h⟩ : SliceExtension A t)) :=
          (continuous_id.prodMk continuous_const).subtype_mk _
        rw [← Set.image_univ]
        exact isCompact_univ.image hc
      · exact isCompact_empty
    apply relativeStar_sigmaCompact_remainder _ (relativeStar_slice_lift A t ht hA) K hK
    intro z
    by_cases he : z.val.2=t
    · left
      have hz : z.val.1∈A := z.property.resolve_left (fun h => h he)
      exact ⟨⟨z.val.1,hz⟩,Subtype.ext (Prod.ext rfl he.symm)⟩
    · right
      obtain ⟨n,hn⟩ := hs z.val.2
      refine ⟨n,?_⟩
      have h : s n≠t := hn.symm ▸ he
      simp only [K,dif_pos h]
      exact ⟨z.val.1,Subtype.ext (Prod.ext rfl hn)⟩

#print axioms relativeStar_slice_lift
#print axioms slice_extension_relative_iff
end FiberKernel


namespace LayeredRepair
open Set Topology FiberKernel
set_option autoImplicit false
set_option warningAsError true
universe u
variable {X : Type u} [TopologicalSpace X]

def Isolated (X : Type u) [TopologicalSpace X] : Set X :=
  {x | IsOpen ({x} : Set X)}

def StarOn (U : Set (Set X)) (E A : Set X) : Prop :=
  ∀ x∈A, ∃ V∈U, x∈V ∧ (V∩E).Nonempty

def FiniteLayerKernels (K : ℕ → Set X) (F : ℕ → Finset X) : Prop :=
  ∀ n, (↑(F n) : Set X) ⊆ K n ∩ Isolated X

theorem isolated_dense_contains (D : Set X) (hD : Dense D) :
    Isolated X⊆D := by
  intro x hx
  obtain ⟨z,hz,hzD⟩ := mem_closure_iff.mp (hD x) {x} hx rfl
  exact (show z=x from hz) ▸ hzD

theorem compact_layer_star (K : Set X) (hK : IsCompact K)
    (hDense : ∀ O : Set X, IsOpen O → (O∩K).Nonempty →
      (O∩(K∩Isolated X)).Nonempty)
    (U : Set (Set X)) (hU : OpenCover U) :
    ∃ F : Finset X, (↑F : Set X)⊆K∩Isolated X ∧ StarOn U F K := by
  classical
  let V := {O∈U | (O∩K).Nonempty}
  have hcov : K⊆⋃ O : V, O.val := by
    intro x hx
    obtain ⟨O,hO,hxO⟩ := hU.2 x
    exact mem_iUnion.mpr ⟨⟨O,hO,x,hxO,hx⟩,hxO⟩
  obtain ⟨G,hG⟩ := hK.elim_finite_subcover (fun O : V => O.val)
    (fun O => hU.1 _ O.property.1) hcov
  have hw (O : V) : ∃ x∈O.val, x∈K∩Isolated X :=
    hDense O.val (hU.1 _ O.property.1) O.property.2
  choose d hdO hdK using hw
  refine ⟨G.image d,?_,?_⟩
  · intro x hx
    obtain ⟨O,_,rfl⟩ := Finset.mem_image.mp hx
    exact hdK O
  · intro x hx
    obtain ⟨O,hO⟩ := mem_iUnion.mp (hG hx)
    obtain ⟨hOG,hxO⟩ := mem_iUnion.mp hO
    exact ⟨O.val,O.property.1,hxO,d O,hdO O,Finset.mem_image.mpr ⟨O,hOG,rfl⟩⟩

/-- Finite selections on disjoint open layers assemble to a
closed-discrete countable kernel, provided the remainder can
avoid the selected witnesses. No compactness needed here. -/
theorem finite_layers_kernel [T1Space X] (K : ℕ → Set X)
    (hK : ∀ n, IsOpen (K n))
    (hd : ∀ n m, n≠m → Disjoint (K n) (K m))
    (R : Set X) (hcover : ∀ x : X, x∈R ∨ ∃ n, x∈K n)
    (F : ℕ → Finset X) (hF : FiniteLayerKernels K F)
    (havoid : ∀ x∈R, ∃ U : Set X, IsOpen U ∧ x∈U ∧
      Disjoint U (⋃ n, (↑(F n) : Set X))) :
    LocalKernel (⋃ n, (↑(F n) : Set X)) := by
  classical
  intro x
  rcases hcover x with hx | ⟨n,hx⟩
  · obtain ⟨U,hU,hxU,hdis⟩ := havoid x hx
    exact ⟨U,hU,hxU,fun y hy hyU => False.elim (Set.disjoint_left.mp hdis hyU hy)⟩
  · let E : Set X := (↑(F n) : Set X) \ {x}
    have hE : IsClosed E := ((F n).finite_toSet.subset (fun _ h => h.1)).isClosed
    refine ⟨K n \ E,(hK n).sdiff hE,⟨hx,fun h => h.2 rfl⟩,?_⟩
    intro y hy hyU
    obtain ⟨m,hyF⟩ := mem_iUnion.mp hy
    have he : n=m := by
      by_contra hn
      exact Set.disjoint_left.mp (hd n m hn) hyU.1 (hF m hyF).1
    subst m
    by_contra hn
    exact hyU.2 ⟨hyF,hn⟩

/-- Complete assembly lemma for P52: compact open layers supply
finite isolated kernels, and a top-remainder selector is repaired
by the same finite-per-level exception mechanism as P26. -/
theorem layered_absolute_star [T1Space X] (K : ℕ → Set X)
    (hKopen : ∀ n, IsOpen (K n)) (hKcompact : ∀ n, IsCompact (K n))
    (hd : ∀ n m, n≠m → Disjoint (K n) (K m))
    (R : Set X) (hcover : ∀ x : X, x∈R ∨ ∃ n, x∈K n)
    (hDense : ∀ n (O : Set X), IsOpen O → (O∩K n).Nonempty →
      (O∩(K n∩Isolated X)).Nonempty)
    (havoid : ∀ F : ℕ → Finset X, FiniteLayerKernels K F →
      ∀ x∈R, ∃ U : Set X, IsOpen U ∧ x∈U ∧
        Disjoint U (⋃ n, (↑(F n) : Set X)))
    (htop : ∀ U : Set (Set X), OpenCover U →
      ∃ F : ℕ → Finset X, FiniteLayerKernels K F ∧
        StarOn U (⋃ n, (↑(F n) : Set X)) R) :
    ∀ U : Set (Set X), OpenCover U → ∀ D : Set X, Dense D →
      ∃ E⊆D, E.Countable ∧ LocalKernel E ∧ StarCovers U E := by
  classical
  intro U hU D hD
  obtain ⟨F,hF,hR⟩ := htop U hU
  have hw (n : ℕ) := compact_layer_star (K n) (hKcompact n) (hDense n) U hU
  choose G hG hGc using hw
  let H (n : ℕ) := F n ∪ G n
  have hH : FiniteLayerKernels K H := by
    intro n x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact hF n hx
    · exact hG n hx
  let E : Set X := ⋃ n, (↑(H n) : Set X)
  refine ⟨E,?_,Set.countable_iUnion (fun n => (H n).finite_toSet.countable),
    finite_layers_kernel K hKopen hd R hcover H hH (havoid H hH),?_⟩
  · intro x hx
    obtain ⟨n,hn⟩ := mem_iUnion.mp hx
    exact isolated_dense_contains D hD (hH n hn).2
  · intro x
    rcases hcover x with hx | ⟨n,hx⟩
    · obtain ⟨O,hO,hxO,y,hyO,hyF⟩ := hR x hx
      obtain ⟨n,hn⟩ := mem_iUnion.mp hyF
      exact ⟨O,hO,hxO,y,hyO,mem_iUnion.mpr ⟨n,Finset.mem_union_left _ hn⟩⟩
    · obtain ⟨O,hO,hxO,y,hyO,hyG⟩ := hGc n x hx
      exact ⟨O,hO,hxO,y,hyO,mem_iUnion.mpr ⟨n,Finset.mem_union_right _ hyG⟩⟩

theorem layer_propertyA [T1Space X]
    (h : ∀ U : Set (Set X), OpenCover U → ∀ D : Set X, Dense D →
      ∃ E⊆D, E.Countable ∧ LocalKernel E ∧ StarCovers U E) :
    PropertyA X ∧ DiscreteStarCountable X := by
  constructor
  · intro U hU D hD
    obtain ⟨E,hED,_,hK,hcov⟩ := h U hU D hD
    exact ⟨E,hED,hK,hcov⟩
  · intro U hU
    obtain ⟨E,_,hc,hK,hcov⟩ := h U hU univ dense_univ
    exact ⟨E,hc,hK,hcov⟩

#print axioms compact_layer_star
#print axioms finite_layers_kernel
#print axioms layered_absolute_star
#print axioms layer_propertyA
end LayeredRepair


namespace FiniteConflict
open Set Topology
open scoped BigOperators
set_option autoImplicit false
set_option warningAsError true
universe u
variable {I : Type u}

/-- Finite directed conflicts of bounded out-degree have a vertex
with at most twice that many undirected conflicts. -/
theorem low_incoming [DecidableEq I] (F : I → Finset I) (d : ℕ) (hb : ∀ i, (F i).card ≤ d)
    (S : Finset I) (hne : S.Nonempty) :
    ∃ x∈S, (S.filter (fun y => x∈F y)).card ≤ d := by
  classical
  by_contra hn
  push_neg at hn
  have hsum : (∑ x ∈ S, (S.filter (fun y => x∈F y)).card) ≤ S.card*d := by
    calc
      _ = ∑ y ∈ S, (S.filter (fun x => x∈F y)).card := by
        simp only [Finset.card_filter]
        rw [Finset.sum_comm]
      _ ≤ ∑ _y ∈ S, d := Finset.sum_le_sum (fun y _ =>
        le_trans (Finset.card_le_card (fun x hx => (Finset.mem_filter.mp hx).2)) (hb y))
      _ = S.card*d := by simp
  have hsum' : S.card*(d+1) ≤ ∑ x ∈ S, (S.filter (fun y => x∈F y)).card := by
    calc
      _ = ∑ _x ∈ S, (d+1) := by simp
      _ ≤ _ := Finset.sum_le_sum (fun x hx => hn x hx)
  have hpos := Finset.card_pos.mpr hne
  rw [Nat.mul_succ] at hsum'
  omega

theorem finite_color (F : I → Finset I) (d : ℕ) (hb : ∀ i, (F i).card ≤ d)
    (S : Finset I) :
    ∃ c : I → Fin (2*d+1), ∀ x∈S, ∀ y∈S, x≠y → y∈F x → c x≠c y := by
  classical
  refine Finset.strongInductionOn S ?_
  intro S ih
  ·
    by_cases hS : S.Nonempty
    · obtain ⟨x,hx,hdeg⟩ := low_incoming F d hb S hS
      obtain ⟨c,hc⟩ := ih (S.erase x) (Finset.erase_ssubset hx)
      let N := F x ∪ S.filter (fun y => x∈F y)
      have hN : N.card ≤ 2*d := by
        calc
          N.card ≤ (F x).card + (S.filter (fun y => x∈F y)).card :=
            Finset.card_union_le _ _
          _ ≤ 2*d := by have := hb x; omega
      have hw : ∃ k : Fin (2*d+1), k∉N.image c := by
        by_contra hn
        push_neg at hn
        have hle : (Finset.univ : Finset (Fin (2*d+1))).card ≤ (N.image c).card :=
          Finset.card_le_card (fun k _ => hn k)
        have hle' := Finset.card_image_le (s := N) (f := c)
        simp at hle
        omega
      obtain ⟨k,hk⟩ := hw
      refine ⟨Function.update c x k,?_⟩
      intro a ha z hz hne hF
      by_cases hax : a=x
      · subst a
        rw [Function.update_self,Function.update_of_ne hne.symm]
        intro he
        apply hk
        exact Finset.mem_image.mpr ⟨z,Finset.mem_union_left _ hF,he.symm⟩
      · by_cases hzx : z=x
        · subst z
          rw [Function.update_of_ne hax,Function.update_self]
          intro he
          apply hk
          exact Finset.mem_image.mpr ⟨a,Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨ha,hF⟩),he⟩
        · rw [Function.update_of_ne hax,Function.update_of_ne hzx]
          exact hc a (Finset.mem_erase.mpr ⟨hax,ha⟩) z (Finset.mem_erase.mpr ⟨hzx,hz⟩) hne hF
    · exact ⟨fun _ => 0,fun x hx => False.elim (hS ⟨x,hx⟩)⟩

/-- Compactness of finite-valued assignments transfers finite
colorability to arbitrary cardinality. -/
theorem bounded_color (F : I → Finset I) (d : ℕ) (hb : ∀ i, (F i).card ≤ d) :
    ∃ c : I → Fin (2*d+1), ∀ x y, x≠y → y∈F x → c x≠c y := by
  classical
  let C := Fin (2*d+1)
  letI : TopologicalSpace C := ⊥
  letI : DiscreteTopology C := ⟨rfl⟩
  letI : CompactSpace C := Finite.compactSpace
  let U (p : I×I) : Set (I → C) :=
    {c | p.1≠p.2 ∧ p.2∈F p.1 ∧ c p.1=c p.2}
  have hU (p : I×I) : IsOpen (U p) := by
    by_cases h : p.1≠p.2 ∧ p.2∈F p.1
    · have he : U p = ⋃ k : C, {c : I → C | c p.1=k} ∩ {c : I → C | c p.2=k} := by
        ext c
        constructor
        · intro hc
          exact mem_iUnion.mpr ⟨c p.2,hc.2.2,rfl⟩
        · intro hc
          obtain ⟨k,h1,h2⟩ := mem_iUnion.mp hc
          exact ⟨h.1,h.2,h1.trans h2.symm⟩
      rw [he]
      apply isOpen_iUnion
      intro k
      change IsOpen (((fun c : I → C => c p.1) ⁻¹' ({k} : Set C)) ∩
        ((fun c : I → C => c p.2) ⁻¹' ({k} : Set C)))
      exact ((isOpen_discrete ({k} : Set C)).preimage (continuous_apply p.1)).inter
        ((isOpen_discrete ({k} : Set C)).preimage (continuous_apply p.2))
    · have he : U p=∅ := by
        ext c
        exact ⟨fun hc => False.elim (h ⟨hc.1,hc.2.1⟩),fun hc => False.elim hc⟩
      rw [he]
      exact isOpen_empty
  apply Classical.byContradiction
  intro hn
  have hcov : (univ : Set (I → C)) ⊆ ⋃ p, U p := by
    intro c _
    apply Classical.byContradiction
    intro h
    apply hn
    refine ⟨c,?_⟩
    intro x y hxy hy hEq
    exact h (mem_iUnion.mpr ⟨(x,y),hxy,hy,hEq⟩)
  obtain ⟨G,hG⟩ := isCompact_univ.elim_finite_subcover U hU hcov
  let S := G.image Prod.fst ∪ G.image Prod.snd
  obtain ⟨c,hc⟩ := finite_color F d hb S
  obtain ⟨p,hp⟩ := mem_iUnion.mp (hG (mem_univ c))
  obtain ⟨hpG,hu⟩ := mem_iUnion.mp hp
  exact hc p.1 (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p,hpG,rfl⟩))
    p.2 (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p,hpG,rfl⟩))
    hu.1 hu.2.1 hu.2.2

/-- Countably many free classes for an arbitrary finite-valued
set mapping. This is the combinatorial core of the layer model. -/
theorem countable_free_color (F : I → Finset I) :
    ∃ c : I → ℕ×ℕ, ∀ x y, x≠y → y∈F x → c x≠c y := by
  classical
  let G (d : ℕ) (x : I) := if (F x).card ≤ d then F x else ∅
  have hG (d : ℕ) (x : I) : (G d x).card ≤ d := by
    dsimp [G]
    split_ifs with h
    · exact h
    · simp
  choose c hc using fun d => bounded_color (G d) d (hG d)
  refine ⟨fun x => ((F x).card,(c (F x).card x).val),?_⟩
  intro x y hxy hy he
  have h1 := congrArg Prod.fst he
  have h2 := congrArg Prod.snd he
  change (F x).card = (F y).card at h1
  change (c (F x).card x).val = (c (F y).card y).val at h2
  have hmem : y∈G (F x).card x := by simp [G,hy]
  apply hc (F x).card x y hxy hmem
  apply Fin.ext
  exact h2.trans (congrArg (fun n => (c n y).val) h1.symm)

#print axioms low_incoming
#print axioms finite_color
#print axioms bounded_color
#print axioms countable_free_color
end FiniteConflict
