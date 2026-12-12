import VariableRankRecovery
import Mathlib.Topology.Baire.Lemmas

namespace BaireIncidenceRecovery
open Set Filter Topology WeakBaseTransfer VariableRankRecovery IsolatedLiftRecovery
universe u v
variable {X : Type u} [TopologicalSpace X]
variable {Y : Type v} [TopologicalSpace Y]

/-- Testing every convergent sequence, including subsequences, gives actual
eventual membership. This is the finite-intersection bridge for observations. -/
theorem every_hit_eventual (y : Y) (W : Set Y)
    (hh : ∀ g : ℕ → Y, Tendsto g atTop (𝓝 y) → (W ∩ range g).Nonempty)
    (g : ℕ → Y) (hg : Tendsto g atTop (𝓝 y)) :
    ∀ᶠ k in atTop, g k ∈ W := by
  classical
  rw [eventually_atTop]
  by_contra! hn
  choose m hm hbad using hn
  have hmt : Tendsto m atTop atTop := tendsto_atTop.mpr fun n =>
    eventually_atTop.mpr ⟨n,fun k hk => hk.trans (hm k)⟩
  obtain ⟨z,hz,⟨i,hi⟩⟩ := hh (g ∘ m) (hg.comp hmt)
  apply hbad i
  change (g ∘ m) i ∈ W
  rwa [hi]

/-- Countably many locally cofinal observations need not themselves be
nested. Finite intersections preserve the universal sequence test. -/
theorem countable_observations_weak_base (B : CountableWeakBase X)
    (f : X → Y) (hf : Continuous f)
    (hq : ∀ U : Set Y, IsOpen U ↔ IsOpen (f ⁻¹' U))
    (W : Y → ℕ → Set Y) (hc : ∀ y n, y ∈ W y n)
    (hlocal : ∀ U : Set Y, IsOpen U → ∀ y ∈ U, ∃ n, W y n ⊆ U)
    (hhit : ∀ y n (g : ℕ → Y), Tendsto g atTop (𝓝 y) →
      (W y n ∩ range g).Nonempty) :
    Nonempty (CountableWeakBase Y) := by
  let V (y : Y) : ℕ → Set Y := Nat.rec (W y 0) (fun n S => S ∩ W y (n+1))
  apply observed_weak_base B f hf hq V
  · intro y n
    induction n with
    | zero => exact hc y 0
    | succ n ih => exact ⟨ih,hc y (n+1)⟩
  · intro y
    exact antitone_nat_of_succ_le fun _ => inter_subset_left
  · intro U hU y hy
    obtain ⟨n,hn⟩ := hlocal U hU y hy
    refine ⟨n,?_⟩
    have hv : V y n ⊆ W y n := by
      cases n with
      | zero => exact Subset.rfl
      | succ n => exact inter_subset_right
    exact hv.trans hn
  · intro y n g hg
    have he : ∀ n, ∀ᶠ k in atTop, g k ∈ V y n := by
      intro n
      induction n with
      | zero => exact every_hit_eventual y (W y 0) (hhit y 0) g hg
      | succ n ih =>
        filter_upwards [ih,every_hit_eventual y (W y (n+1)) (hhit y (n+1)) g hg] with k h1 h2
        exact ⟨h1,h2⟩
    obtain ⟨N,hN⟩ := eventually_atTop.mp (he n)
    exact ⟨g N,hN N le_rfl,⟨N,rfl⟩⟩

section LocalLift
variable [RegularSpace X] [T2Space Y]

/-- For an open map, every nonempty relatively open part of a fiber is a
support hitting the real lift-limit set. No closure of that set is substituted. -/
theorem open_local_range_hit (B : CountableWeakBase X) (f : X → Y)
    (hf : Continuous f) (hop : IsOpenMap f) (y : Y) (O : Set X)
    (ho : IsOpen O) (hne : ((f ⁻¹' {y}) ∩ O).Nonempty)
    (g : ℕ → Y) (hg : Tendsto g atTop (𝓝 y)) :
    Hits f ((f ⁻¹' {y}) ∩ O) g := by
  classical
  obtain ⟨x,hxy,hxO⟩ := hne
  by_cases hy : y ∈ range g
  · exact ⟨x,⟨hxy,hxO⟩,fun _ => x,tendsto_const_nhds,fun _ => hxy ▸ hy⟩
  obtain ⟨C,hCn,hCc,hCs⟩ := exists_mem_nhds_isClosed_subset (ho.mem_nhds hxO)
  have hxC : x ∈ interior C := mem_interior_iff_mem_nhds.mpr hCn
  let A := C ∩ f ⁻¹' range g
  have hxcl : x ∈ closure A := by
    rw [mem_closure_iff]
    intro U hU hxU
    have him : IsOpen (f '' (U ∩ interior C)) := hop _ (hU.inter isOpen_interior)
    have hym : y ∈ f '' (U ∩ interior C) := ⟨x,⟨hxU,hxC⟩,hxy⟩
    obtain ⟨N,hN⟩ := eventually_atTop.mp (tendsto_nhds.mp hg _ him hym)
    obtain ⟨z,hz,hfz⟩ := hN N le_rfl
    exact ⟨z,hz.1,interior_subset hz.2,N,hfz.symm⟩
  have hA : ¬ IsClosed A := by
    intro hc
    have hxA : x ∈ A := hc.closure_eq ▸ hxcl
    exact hy (hxy ▸ hxA.2)
  obtain ⟨z,hz,h,hh,hlim⟩ := nonclosed_sequence B A hA
  have hzC : z ∈ C := hCc.mem_of_tendsto hlim (Eventually.of_forall fun n => (hh n).1)
  have hzy : f z ∈ insert y (range g) :=
    hg.isCompact_insert_range.isClosed.mem_of_tendsto
      (hf.continuousAt.tendsto.comp hlim) (Eventually.of_forall fun n => Or.inr (hh n).2)
  have he : f z = y := by
    rcases hzy with hzy|hzy
    · exact hzy
    · exact False.elim (hz ⟨hzC,hzy⟩)
  exact ⟨z,⟨he,hCs hzC⟩,h,hlim,fun n => (hh n).2⟩
end LocalLift

abbrev Fiber (f : X → Y) (y : Y) := {x : X // f x = y}

def Good (B : CountableWeakBase X) (f : X → Y) (y : Y)
    (U : Set Y) (n : ℕ) : Set (Fiber f y) :=
  {x | f '' B.sets x.val n ⊆ U}

omit [TopologicalSpace Y] in
/-- Real rank incidences, open as a function of the center in its fiber,
make the rank-good sets closed. This is an additional structural hypothesis,
NOT inferred from an arbitrary weak base. -/
theorem open_incidence_closed_good (B : CountableWeakBase X) (f : X → Y)
    (y : Y) (n : ℕ)
    (ho : ∀ z : Y, IsOpen {x : Fiber f y | z ∈ f '' B.sets x.val n})
    (U : Set Y) : IsClosed (Good B f y U n) := by
  classical
  have he : Good B f y U n =
      (⋃ z : {z : Y // z ∉ U}, {x : Fiber f y | z.val ∈ f '' B.sets x.val n})ᶜ := by
    ext x
    constructor
    · intro hx hx'
      obtain ⟨z,hz⟩ := mem_iUnion.mp hx'
      exact z.property (hx hz)
    · intro hx z hz
      by_contra hnot
      exact hx (mem_iUnion.mpr ⟨⟨z,hnot⟩,hz⟩)
  rw [he]
  exact (isOpen_iUnion fun z : {z : Y // z ∉ U} => ho z.val).isClosed_compl

/-- A countable pi-base of actual fiber windows and closed rank-good sets
recover local cofinality by the Baire theorem. No finite transversal is needed. -/
theorem baire_rank_cofinal (B : CountableWeakBase X) (f : X → Y)
    (hf : Continuous f) (y : Y) [BaireSpace (Fiber f y)] [Nonempty (Fiber f y)]
    (O : ℕ → Set X)
    (hpi : ∀ P : Set (Fiber f y), IsOpen P → P.Nonempty →
      ∃ k, ∀ x : Fiber f y, x.val ∈ O k → x ∈ P)
    (U : Set Y) (hU : IsOpen U) (hy : y ∈ U)
    (hc : ∀ n, IsClosed (Good B f y U n)) :
    ∃ n k, RankImage B f ((f ⁻¹' {y}) ∩ O k) (fun _ => n) ⊆ U := by
  have hcov : (⋃ n, Good B f y U n) = univ := by
    apply eq_univ_of_forall
    intro x
    have hx : x.val ∈ f ⁻¹' U := by
      change f x.val ∈ U
      rw [x.property]
      exact hy
    obtain ⟨n,hn⟩ := (B.open_iff _).mp (hU.preimage hf) x.val hx
    refine mem_iUnion.mpr ⟨n,?_⟩
    rintro z ⟨w,hw,rfl⟩
    exact hn hw
  obtain ⟨n,hn⟩ := nonempty_interior_of_iUnion_of_closed hc hcov
  obtain ⟨k,hk⟩ := hpi _ isOpen_interior hn
  refine ⟨n,k,?_⟩
  intro z hz
  obtain ⟨x,⟨hx,ho⟩,w,hw,rfl⟩ := mem_iUnion₂.mp hz
  have hg : (⟨x,hx⟩ : Fiber f y) ∈ Good B f y U n :=
    interior_subset (hk ⟨x,hx⟩ ho)
  exact hg ⟨w,hw,rfl⟩

/-- Full conditional weak-base recovery from Baire fibers with countable
pi-windows and closed rank-good sets. The proof uses actual open-map lifts
and all-open-set recovery; the centers may vary with the observation. -/
theorem baire_open_fiber_weak_base [RegularSpace X] [T2Space X] [T2Space Y]
    (B : CountableWeakBase X) (f : X → Y) (hf : Continuous f)
    (hop : IsOpenMap f) (hs : Function.Surjective f)
    (hB : ∀ y, BaireSpace (Fiber f y))
    (O : Y → ℕ → Set X) (ho : ∀ y k, IsOpen (O y k))
    (hne : ∀ y k, ((f ⁻¹' {y}) ∩ O y k).Nonempty)
    (hpi : ∀ y (P : Set (Fiber f y)), IsOpen P → P.Nonempty →
      ∃ k, ∀ x : Fiber f y, x.val ∈ O y k → x ∈ P)
    (hc : ∀ y U n, IsOpen U → IsClosed (Good B f y U n)) :
    Nonempty (CountableWeakBase Y) := by
  classical
  have hq : ∀ U : Set Y, IsOpen U ↔ IsOpen (f ⁻¹' U) := by
    intro U
    constructor
    · exact fun h => h.preimage hf
    · intro h
      have eq : f '' (f ⁻¹' U) = U := Set.image_preimage_eq _ hs
      rw [← eq]
      exact hop _ h
  obtain ⟨e,he⟩ := exists_surjective_nat (ℕ × ℕ)
  let W (y : Y) (j : ℕ) :=
    RankImage B f ((f ⁻¹' {y}) ∩ O y (e j).2) (fun _ => (e j).1)
  apply countable_observations_weak_base B f hf hq W
  · intro y j
    obtain ⟨x,hx,ho'⟩ := hne y (e j).2
    exact mem_iUnion₂.mpr ⟨x,⟨hx,ho'⟩,x,B.center x _,hx⟩
  · intro U hU y hy
    letI : BaireSpace (Fiber f y) := hB y
    letI : Nonempty (Fiber f y) := ⟨⟨(hs y).choose,(hs y).choose_spec⟩⟩
    obtain ⟨n,k,hsub⟩ := baire_rank_cofinal B f hf y (O y) (hpi y)
      U hU hy (fun n => hc y U n hU)
    obtain ⟨j,hj⟩ := he (n,k)
    refine ⟨j,?_⟩
    simpa only [W,hj] using hsub
  · intro y j g hg
    exact rank_image_hits B f _ _ g
      (open_local_range_hit B f hf hop y (O y (e j).2) (ho y _) (hne y _) g hg)

#print axioms every_hit_eventual
#print axioms countable_observations_weak_base
#print axioms open_local_range_hit
#print axioms open_incidence_closed_good
#print axioms baire_rank_cofinal
#print axioms baire_open_fiber_weak_base
end BaireIncidenceRecovery
