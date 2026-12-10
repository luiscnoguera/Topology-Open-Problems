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
