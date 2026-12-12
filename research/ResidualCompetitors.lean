import UpperRankRecovery
import ClosedSliceRecovery
namespace ResidualCompetitors
open Set Filter Topology WeakBaseTransfer CompactFiberStationarity
  VietorisFiberRecovery UpperRankRecovery
universe u v
variable {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
variable {Y : Type v} [TopologicalSpace Y] [T2Space Y] [RegularSpace Y]

/-- A countable family of actual closed stationary envelopes. No
monotonicity is required here; finite intersections may be taken. -/
def Admissible (f : X → Y) (y : Y) (C : ℕ → Set X) : Prop :=
  (∀ n, IsClosed (C n)) ∧ (∀ n, f ⁻¹' {y} ⊆ C n) ∧
    ∀ n, Stationary (f ⁻¹' {y}) (C n)

/-- Negation of the one-excluded-point-per-other-fiber goal. The surviving
fiber can depend on the entire countable family, not merely one test. -/
def Failure (f : X → Y) (y : Y) : Prop :=
  ∀ C : ℕ → Set X, Admissible f y C →
    ∃ z : Y, z ≠ y ∧ ∀ n, z ∈ FiberContained f (C n)

/-- No countable tests isolate y even RELATIVE to a previously surviving
closed residual. This follows by actual construction of refined envelopes. -/
theorem residual_countable_open_tests (B : CountableWeakBase X)
    (f : X → Y) (hf : Continuous f) (hs : Function.Surjective f)
    (y : Y) (hbad : Failure f y)
    (C : ℕ → Set X) (hC : Admissible f y C)
    (U : ℕ → Set Y) (hU : ∀ n, IsOpen (U n)) (hyU : ∀ n, y ∈ U n) :
    ∃ z : Y, z ≠ y ∧ (∀ n, z ∈ FiberContained f (C n)) ∧
      ∀ n, z ∈ U n := by
  classical
  choose D hDn hDc hDU using fun n =>
    exists_mem_nhds_isClosed_subset ((hU n).mem_nhds (hyU n))
  let E (n : ℕ) := C n ∩ f ⁻¹' D n
  have hF : ∀ n, f ⁻¹' {y} ⊆ E n := by
    intro n x hx
    refine ⟨hC.2.1 n hx,?_⟩
    change f x ∈ D n
    have he : f x = y := hx
    rw [he]
    exact mem_of_mem_nhds (hDn n)
  have hE : Admissible f y E := by
    refine ⟨fun n => (hC.1 n).inter ((hDc n).preimage hf),hF,?_⟩
    intro n
    apply (stationary_iff_hit B _ _ (hF n)).mpr
    intro x hx g hg
    have hfg : Tendsto (f ∘ g) atTop (𝓝 y) := by
      have he : f x = y := hx
      rw [← he]
      exact hf.continuousAt.tendsto.comp hg
    have heC := stationary_upper_eventual B f hf y (C n)
      (hC.2.1 n) (hC.2.2 n) _ hfg
    obtain ⟨N,hN⟩ := eventually_atTop.mp (heC.and (hfg (hDn n)))
    exact ⟨g N,⟨N,rfl⟩,⟨(hN N le_rfl).1 rfl,(hN N le_rfl).2⟩⟩
  obtain ⟨z,hzy,hz⟩ := hbad E hE
  refine ⟨z,hzy,fun n x hx => (hz n hx).1,?_⟩
  intro n
  obtain ⟨x,hx⟩ := hs z
  have hm : f x ∈ D n := (hz n hx).2
  rw [hx] at hm
  exact hDU n hm

/-- If global countable separation fails, EVERY previously selected
countable family leaves a genuine convergent sequence of surviving fibers,
rather than just a different surviving fiber for each test. -/
theorem residual_surviving_sequence (B : CountableWeakBase X)
    (f : X → Y) (hf : Continuous f) (ho : IsOpenMap f)
    (hc : IsClosedMap f) (hs : Function.Surjective f)
    (y : Y) (hbad : Failure f y) (C : ℕ → Set X) (hC : Admissible f y C) :
    ∃ g : ℕ → Y, Tendsto g atTop (𝓝 y) ∧
      (∀ j, g j ≠ y) ∧ ∀ j n, g j ∈ FiberContained f (C n) := by
  classical
  let K : Set Y := ⋂ n, FiberContained f (C n)
  have hK : IsClosed K := isClosed_iInter fun n =>
    fiber_contained_closed f ho (C n) (hC.1 n)
  let A := K \ {y}
  have hyA : y ∉ A := fun h => h.2 rfl
  have hA : ¬ IsClosed A := by
    intro ha
    obtain ⟨z,hzy,hz,hza⟩ := residual_countable_open_tests B f hf hs y hbad C hC
      (fun _ => Aᶜ) (fun _ => ha.isOpen_compl) (fun _ => hyA)
    exact hza 0 ⟨mem_iInter.mpr hz,hzy⟩
  have hp : ¬ IsClosed (f ⁻¹' A) := by
    intro hp
    apply hA
    have he : f '' (f ⁻¹' A) = A := by
      ext z
      constructor
      · rintro ⟨x,hx,rfl⟩
        exact hx
      · intro hz
        obtain ⟨x,hx⟩ := hs z
        exact ⟨x,by change f x ∈ A; rwa [hx],hx⟩
    rw [← he]
    exact hc _ hp
  obtain ⟨x,hx,h,hh,hl⟩ := IsolatedLiftRecovery.nonclosed_sequence B _ hp
  have hlim := hf.continuousAt.tendsto.comp hl
  have hfxK : f x ∈ K := hK.mem_of_tendsto hlim
    (Eventually.of_forall fun n => (hh n).1)
  have hxy : f x = y := by
    by_contra hn
    exact hx ⟨hfxK,hn⟩
  refine ⟨f ∘ h,?_,fun j => (hh j).2,fun j n => mem_iInter.mp (hh j).1 n⟩
  rw [← hxy]
  exact hlim

omit [RegularSpace Y] [T2Space Y] [TopologicalSpace Y] in
/-- Closed envelopes from arbitrary variable-rank assignments are admissible.
The proof uses actual sequential neighborhoods at each center. -/
theorem rank_family_admissible (B : CountableWeakBase X) (f : X → Y)
    (y : Y) (r : ℕ → X → ℕ) :
    Admissible f y (fun n => closure (SourceRanks B (f ⁻¹' {y}) (r n))) := by
  have hF : ∀ n, f ⁻¹' {y} ⊆ closure (SourceRanks B (f ⁻¹' {y}) (r n)) :=
    fun n x hx => subset_closure (mem_iUnion₂.mpr ⟨x,hx,B.center _ _⟩)
  refine ⟨fun _ => isClosed_closure,hF,?_⟩
  intro n
  apply (stationary_iff_hit B _ _ (hF n)).mpr
  intro x hx g hg
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (weakset_sequential B.toWeakBase x _ ⟨r n x,rfl⟩ g hg)
  exact ⟨g N,⟨N,rfl⟩,subset_closure (mem_iUnion₂.mpr ⟨x,hx,hN N le_rfl⟩)⟩

/-- Under global failure the sequence can pass the actual, unclosed
rank tests simultaneously on each finite prefix. The limit remains y. -/
theorem residual_actual_rank_diagonal (B : CountableWeakBase X)
    (f : X → Y) (hf : Continuous f) (ho : IsOpenMap f)
    (hc : IsClosedMap f) (hs : Function.Surjective f)
    (y : Y) (hbad : Failure f y) (r : ℕ → X → ℕ) :
    ∃ g : ℕ → Y, Tendsto g atTop (𝓝 y) ∧ (∀ j, g j ≠ y) ∧
      (∀ j n, g j ∈ FiberContained f (closure (SourceRanks B (f ⁻¹' {y}) (r n)))) ∧
      ∀ j n, n ≤ j → g j ∈ FiberContained f (SourceRanks B (f ⁻¹' {y}) (r n)) := by
  classical
  obtain ⟨g,hg,hm,hclosed⟩ := residual_surviving_sequence B f hf ho hc hs y hbad _
    (rank_family_admissible B f y r)
  have hstep : ∀ j : ℕ, ∃ N : ℕ, ∀ k ≥ N, ∀ i ≤ j,
      g k ∈ FiberContained f (SourceRanks B (f ⁻¹' {y}) (r i)) := by
    intro j
    induction j with
    | zero =>
      obtain ⟨N,hN⟩ := eventually_atTop.mp (upper_rank_eventual B f hf hc y (r 0) g hg)
      exact ⟨N,fun k hk i hi => by simpa [Nat.eq_zero_of_le_zero hi] using hN k hk⟩
    | succ j ih =>
      obtain ⟨N,hN⟩ := ih
      obtain ⟨M,hM⟩ := eventually_atTop.mp (upper_rank_eventual B f hf hc y (r (j+1)) g hg)
      refine ⟨max N M,fun k hk i hi => ?_⟩
      by_cases he : i = j+1
      · rw [he]
        exact hM k (le_trans (le_max_right _ _) hk)
      · exact hN k (le_trans (le_max_left _ _) hk) i (by omega)
  choose N hN using hstep
  let m (j : ℕ) := max j (N j)
  have hmt : Tendsto m atTop atTop := tendsto_atTop.mpr fun j =>
    eventually_atTop.mpr ⟨j,fun k hk => hk.trans (le_max_left _ _)⟩
  exact ⟨g ∘ m,hg.comp hmt,fun j => hm (m j),fun j n => hclosed (m j) n,
    fun j n hn => hN j (m j) (le_max_right _ _) n hn⟩

#print axioms residual_countable_open_tests
#print axioms residual_surviving_sequence
#print axioms rank_family_admissible
#print axioms residual_actual_rank_diagonal
end ResidualCompetitors
