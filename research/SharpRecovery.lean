import StarRefinementRecovery
import P92FiniteLiftCompression

namespace SharpRecovery
open Set Filter Topology StarRefinementRecovery WeakBaseTransfer FiniteLiftCompression
universe u v w
variable {X : Type u} [TopologicalSpace X]

/-- The shell construction is a genuine locally finite OPEN refinement.
Only the smaller A_n need cover, and each closure A_n lies in B_n.
Neither normality nor countable paracompactness is assumed. -/
theorem countable_shells (A B : ℕ → Set X)
    (ha : ∀ n, IsOpen (A n)) (hb : ∀ n, IsOpen (B n))
    (hcl : ∀ n, closure (A n) ⊆ B n)
    (hcov : ∀ x : X, ∃ n, x ∈ A n) :
    ∃ V : ℕ → Set X, (∀ n, IsOpen (V n)) ∧ LocallyFinite V ∧
      (∀ x : X, ∃ n, x ∈ V n) ∧ ∀ n, V n ⊆ B n := by
  classical
  let R (n : ℕ) : Set X := ⋃ j ∈ (↑(Finset.range n) : Set ℕ), closure (A j)
  have hR (n : ℕ) : IsClosed (R n) :=
    (Finset.range n).finite_toSet.isClosed_biUnion (fun _ _ => isClosed_closure)
  let V (n : ℕ) : Set X := B n \ R n
  refine ⟨V,fun n => (hb n).inter (hR n).isOpen_compl,?_,?_,fun _ => diff_subset⟩
  · intro x
    obtain ⟨N,hN⟩ := hcov x
    refine ⟨A N,(ha N).mem_nhds hN,(Finset.range (N+1)).finite_toSet.subset ?_⟩
    intro n hn
    obtain ⟨z,hzV,hzA⟩ := hn
    apply Finset.mem_range.mpr
    by_contra! h
    exact hzV.2 (mem_iUnion₂.mpr ⟨N,Finset.mem_range.mpr (by omega),subset_closure hzA⟩)
  · intro x
    have ex : ∃ n, x ∈ B n := by
      obtain ⟨n,hn⟩ := hcov x
      exact ⟨n,hcl n (subset_closure hn)⟩
    let n := Nat.find ex
    refine ⟨n,Nat.find_spec ex,?_⟩
    intro hx
    obtain ⟨j,hj,hxj⟩ := mem_iUnion₂.mp hx
    exact Nat.find_min ex (Finset.mem_range.mp hj) (hcl j hxj)

theorem closure_subset_star (U : Set (Set X))
    (ho : ∀ O ∈ U, IsOpen O) (hcov : Covers U) (A : Set X) :
    closure A ⊆ star U A := by
  intro x hx
  obtain ⟨O,hO,hxO⟩ := hcov x
  exact ⟨O,hO,hxO,(mem_closure_iff.mp hx) O (ho O hO) hxO⟩

/-- A countable dense union of members of an arbitrary open cover produces
a locally finite open refinement by the actual second cover-member stars. -/
theorem weakly_lindelof_two_half (U : Set (Set X))
    (ho : ∀ O ∈ U, IsOpen O) (hcov : Covers U)
    (C : ℕ → Set X) (_hC : ∀ n, C n ∈ U)
    (hD : Dense (⋃ n, C n)) :
    ∃ V : ℕ → Set X, (∀ n, IsOpen (V n)) ∧ LocallyFinite V ∧
      (∀ x : X, ∃ n, x ∈ V n) ∧ ∀ n, V n ⊆ iterStar U 2 (C n) := by
  apply countable_shells (fun n => iterStar U 1 (C n))
      (fun n => iterStar U 2 (C n))
  · intro n
    exact iterStar_open U ho 0 (C n)
  · intro n
    exact iterStar_open U ho 1 (C n)
  · intro n
    exact closure_subset_star U ho hcov _
  · intro x
    obtain ⟨O,hO,hxO⟩ := hcov x
    obtain ⟨z,hzO,hzD⟩ := dense_iff_inter_open.mp hD O (ho O hO) ⟨x,hxO⟩
    obtain ⟨n,hzn⟩ := mem_iUnion.mp hzD
    exact ⟨n,O,hO,hxO,z,hzO,hzn⟩

omit [TopologicalSpace X] in
theorem split_point_three (U : Set (Set X)) (x y : X) :
    y ∈ iterStar U 3 {x} ↔
      ∃ O ∈ U, x ∈ O ∧ y ∈ iterStar U 2 O := by
  let T : Set (Set X) := {O | O ∈ U ∧ x ∈ O}
  have hs : iterStar U 1 {x} = ⋃₀ T := by
    ext z
    constructor
    · rintro ⟨O,hO,hz,w,hw,hwx⟩
      have he : w = x := hwx
      exact mem_sUnion.mpr ⟨O,⟨hO,he ▸ hw⟩,hz⟩
    · intro hz
      obtain ⟨O,hO,hzO⟩ := mem_sUnion.mp hz
      exact ⟨O,hO.1,hzO,x,hO.2,rfl⟩
  change y ∈ iterStar U 2 (iterStar U 1 {x}) ↔ _
  rw [hs,iterStar_sUnion]
  constructor
  · rintro ⟨O,hO,hy⟩
    exact ⟨O,hO.1,hO.2,hy⟩
  · rintro ⟨O,hO,hx,hy⟩
    exact ⟨O,⟨hO,hx⟩,hy⟩

def SplitIndex {I : Type v} (U : Set (Set X)) (p : I → X) :=
  Σ i : I, {O : Set X // O ∈ U ∧ p i ∈ O}

/-- Finite center incidence is sufficient for the actual half-step recovery.
The output retains openness, all point coverage, and local finiteness;
it is not merely a set-theoretic union identity. -/
theorem point_finite_three_to_two_half {I : Type v}
    (U : Set (Set X)) (ho : ∀ O ∈ U, IsOpen O)
    (V : I → Set X) (hVo : ∀ i, IsOpen (V i))
    (hLF : LocallyFinite V) (hcov : ∀ x : X, ∃ i, x ∈ V i)
    (p : I → X) (hsub : ∀ i, V i ⊆ iterStar U 3 {p i})
    (hpf : ∀ i, {O : Set X | O ∈ U ∧ p i ∈ O}.Finite) :
    ∃ S : SplitIndex U p → Set X, (∀ j, IsOpen (S j)) ∧
      LocallyFinite S ∧ (∀ x : X, ∃ j, x ∈ S j) ∧
      ∀ j, S j ⊆ iterStar U 2 j.2.val := by
  classical
  let S (j : SplitIndex U p) : Set X := V j.1 ∩ iterStar U 2 j.2.val
  refine ⟨S,fun j => (hVo j.1).inter (iterStar_open U ho 1 j.2.val),?_,?_,
    fun _ => inter_subset_right⟩
  · intro x
    obtain ⟨N,hN,hfin⟩ := hLF x
    let J (i : I) : Set (SplitIndex U p) :=
      range (fun O : {O : Set X // O ∈ U ∧ p i ∈ O} => (⟨i,O⟩ : SplitIndex U p))
    have hJ (i : I) : (J i).Finite := by
      haveI : Finite {O : Set X // O ∈ U ∧ p i ∈ O} := hpf i
      exact finite_range _
    refine ⟨N,hN,(hfin.biUnion (fun i _ => hJ i)).subset ?_⟩
    rintro ⟨i,O⟩ ⟨z,hzS,hzN⟩
    exact mem_iUnion₂.mpr ⟨i,⟨z,hzS.1,hzN⟩,⟨O,rfl⟩⟩
  · intro x
    obtain ⟨i,hi⟩ := hcov x
    obtain ⟨O,hO,hp,hx⟩ := (split_point_three U (p i) x).mp (hsub i hi)
    exact ⟨⟨i,⟨O,hO,hp⟩⟩,hi,hx⟩

section Lift
variable [T2Space X]
variable {Y : Type w} [TopologicalSpace Y]

def LiftLimits (f : X → Y) (g : ℕ → Y) : Set X :=
  {x | ∃ h : ℕ → X, Tendsto h atTop (𝓝 x) ∧ ∀ n, f (h n) ∈ range g}

/-- The order of the finite-center and rank quantifiers can be exchanged
exactly. The conclusion is a real convergent lift, not a cluster point.
No compactness or map regularity is assumed in this equivalence. -/
omit [TopologicalSpace Y] in
theorem finite_rank_test_iff (B : CountableWeakBase X) (f : X → Y)
    (F : Finset X) (g : ℕ → Y) :
    (∃ x ∈ F, x ∈ LiftLimits f g) ↔
      ∀ n, ∃ x ∈ F, (f '' B.sets x n ∩ range g).Nonempty := by
  classical
  constructor
  · rintro ⟨x,hx,h,hh,hm⟩ n
    obtain ⟨N,hN⟩ := eventually_atTop.mp
      (weakset_sequential B.toWeakBase x (B.sets x n) ⟨n,rfl⟩ h hh)
    exact ⟨x,hx,f (h N),⟨h N,hN N le_rfl,rfl⟩,hm N⟩
  · intro htest
    have hgood : ∃ x ∈ F, ∀ n, (f '' B.sets x n ∩ range g).Nonempty := by
      by_contra! hn
      have ht : ∀ x : {x // x ∈ F}, ∃ n,
          ¬ (f '' B.sets x.val n ∩ range g).Nonempty :=
        fun x => by simpa only [Set.not_nonempty_iff_eq_empty] using hn x.val x.property
      choose N hN using ht
      obtain ⟨x,hx,z,hz,hzg⟩ := htest (F.attach.sup N)
      apply hN ⟨x,hx⟩
      obtain ⟨a,ha,rfl⟩ := hz
      exact ⟨f a,⟨a,B.mono x (Finset.le_sup (f := N) (by simp)) ha,rfl⟩,hzg⟩
    obtain ⟨x,hx,hall⟩ := hgood
    have ex : ∀ n, ∃ z ∈ B.sets x n, f z ∈ range g := by
      intro n
      obtain ⟨w,⟨z,hz,rfl⟩,hw⟩ := hall n
      exact ⟨z,hz,hw⟩
    choose h hh hm using ex
    refine ⟨x,hx,h,tendsto_nhds.mpr ?_,hm⟩
    intro U hU hxU
    obtain ⟨n,hn⟩ := (B.open_iff U).mp hU x hxU
    exact eventually_atTop.mpr ⟨n,fun m hmn => hn (B.mono x hmn (hh m))⟩

/-- The finite rank tests recover the entire weak-base open-set criterion
in the image, using the already audited finite-lift recomposition. -/
theorem finite_rank_test_weak_base (B : CountableWeakBase X)
    (f : X → Y) (hf : Continuous f)
    (hq : ∀ U : Set Y, IsOpen U ↔ IsOpen (f ⁻¹' U))
    (F : Y → Finset X) (hF : ∀ y x, x ∈ F y → f x = y)
    (htest : ∀ y (g : ℕ → Y), Tendsto g atTop (𝓝 y) →
      ∀ n, ∃ x ∈ F y, (f '' B.sets x n ∩ range g).Nonempty) :
    Nonempty (CountableWeakBase Y) := by
  refine ⟨finiteLiftWeakBase B f hf hq F hF ?_⟩
  intro y g hg
  obtain ⟨x,hx,h,hh,hm⟩ := (finite_rank_test_iff B f (F y) g).mpr (htest y g hg)
  refine ⟨x,hx,h,hh,?_⟩
  intro n
  obtain ⟨m,hm'⟩ := hm n
  exact ⟨m,hm'.symm⟩

end Lift

#print axioms countable_shells
#print axioms closure_subset_star
#print axioms weakly_lindelof_two_half
#print axioms split_point_three
#print axioms point_finite_three_to_two_half
#print axioms finite_rank_test_iff
#print axioms finite_rank_test_weak_base
end SharpRecovery
