import VietorisFiberRecovery

namespace UpperRankRecovery
open Set Filter Topology WeakBaseTransfer VariableRankRecovery
  CompactFiberStationarity VietorisFiberRecovery
universe u v
variable {X : Type u} [TopologicalSpace X] [T2Space X]
variable {Y : Type v} [TopologicalSpace Y] [T2Space Y]

/-- Closedness controls EVERY choice of lifts over a convergent sequence
omitting its limit. Compactness is not needed for this extraction. -/
theorem closed_selection_subseq (B : CountableWeakBase X) (f : X → Y)
    (hf : Continuous f) (hc : IsClosedMap f)
    (y : Y) (g : ℕ → Y) (hg : Tendsto g atTop (𝓝 y))
    (hmiss : y ∉ range g) (h : ℕ → X) (hh : ∀ n, f (h n) = g n) :
    ∃ x, f x = y ∧ ∃ m : ℕ → ℕ, StrictMono m ∧ Tendsto (h ∘ m) atTop (𝓝 x) := by
  classical
  have he : f ∘ h = g := funext hh
  have hA : ¬ IsClosed (range h) := by
    intro hAc
    have hmem : y ∈ f '' range h := (hc _ hAc).mem_of_tendsto hg
      (Eventually.of_forall fun n => ⟨h n,⟨n,rfl⟩,hh n⟩)
    obtain ⟨z,⟨n,rfl⟩,hz⟩ := hmem
    exact hmiss ⟨n,(hh n).symm.trans hz⟩
  obtain ⟨x,hx,l,hl,hlim⟩ := IsolatedLiftRecovery.nonclosed_sequence B _ hA
  obtain ⟨m,hm,k,hk,hke⟩ := range_lift_subsequence id continuous_id x x rfl h hx l hlim hl
  have hk' : k = h ∘ m := funext hke
  rw [hk'] at hk
  have hfy : Tendsto (f ∘ (h ∘ m)) atTop (𝓝 y) := by
    have eq : f ∘ (h ∘ m) = g ∘ m := funext fun n => hh (m n)
    rw [eq]
    exact hg.comp hm.tendsto_atTop
  exact ⟨x,tendsto_nhds_unique (hf.continuousAt.tendsto.comp hk) hfy,m,hm,hk⟩

def SourceRanks (B : CountableWeakBase X) (F : Set X) (r : X → ℕ) : Set X :=
  ⋃ x ∈ F, B.sets x (r x)

/-- For every variable-rank assignment on the whole fiber, the eventual
test holds for the ENTIRE lifted fibers, not just a point of each one. -/
theorem upper_rank_eventual (B : CountableWeakBase X) (f : X → Y)
    (hf : Continuous f) (hc : IsClosedMap f) (y : Y) (r : X → ℕ)
    (g : ℕ → Y) (hg : Tendsto g atTop (𝓝 y)) :
    ∀ᶠ n in atTop, g n ∈ FiberContained f (SourceRanks B (f ⁻¹' {y}) r) := by
  classical
  let D := SourceRanks B (f ⁻¹' {y}) r
  have hF : f ⁻¹' {y} ⊆ D := fun x hx =>
    mem_iUnion₂.mpr ⟨x,hx,B.center _ _⟩
  rw [eventually_atTop]
  by_contra! hn
  have hbad : ∀ N : ℕ, ∃ n ≥ N, ∃ x, f x = g n ∧ x ∉ D := by
    intro N
    obtain ⟨n,hnN,hnD⟩ := hn N
    obtain ⟨x,hx,hxD⟩ := not_subset.mp hnD
    exact ⟨n,hnN,x,hx,hxD⟩
  choose m hm h hh using hbad
  have hmt : Tendsto m atTop atTop := tendsto_atTop.mpr fun n =>
    eventually_atTop.mpr ⟨n,fun k hk => hk.trans (hm k)⟩
  have hmiss : y ∉ range (g ∘ m) := by
    rintro ⟨n,hn⟩
    exact (hh n).2 (hF ((hh n).1.trans hn))
  obtain ⟨x,hx,k,hk,hl⟩ := closed_selection_subseq B f hf hc y (g ∘ m)
    (hg.comp hmt) hmiss h (fun n => (hh n).1)
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (weakset_sequential B.toWeakBase x _ ⟨r x,rfl⟩ _ hl)
  exact (hh (k N)).2 (mem_iUnion₂.mpr ⟨x,hx,hN N le_rfl⟩)

/-- A countable stationary family need separate only ONE point in each
other fiber. Taking the saturated cores removes the entire other fiber.
This is the actual recovery of the ambient weak-character requirement. -/
theorem one_point_per_fiber_envelopes [CompactSpace X]
    (B : CountableWeakBase X) (f : X → Y) (hf : Continuous f) (ho : IsOpenMap f)
    (y : Y) (C : ℕ → Set X)
    (hc : ∀ n, IsClosed (C n)) (ha : Antitone C)
    (hF : ∀ n, f ⁻¹' {y} ⊆ C n)
    (hs : ∀ n, Stationary (f ⁻¹' {y}) (C n))
    (hsep : ∀ z : Y, z ≠ y → ∃ n, ∃ x : X, f x = z ∧ x ∉ C n) :
    ∃ D : ℕ → Set X, (∀ n, IsClosed (D n)) ∧ Antitone D ∧
      (∀ n, f ⁻¹' {y} ⊆ D n) ∧
      (∀ x, (∀ n, x ∈ D n) → f x = y) ∧
      ∀ n, Stationary (f ⁻¹' {y}) (D n) := by
  let D (n : ℕ) := f ⁻¹' FiberContained f (C n)
  have hcore n := saturated_stationary_core B f hf ho y (C n) (hc n) (hF n) (hs n)
  refine ⟨D,fun n => (hcore n).1,?_,fun n => (hcore n).2.1,?_,
    fun n => (hcore n).2.2.2⟩
  · intro n m hnm x hx
    exact fun z hz => ha hnm (hx hz)
  · intro x hx
    by_contra hn
    obtain ⟨n,z,hz,hnz⟩ := hsep (f x) hn
    exact hnz (hx n hz)

/-- In particular the weaker condition can be checked on closed variable
rank envelopes: stationarity is recovered automatically from the weak
sets at all centers of the fiber. -/
theorem one_point_rank_envelopes [CompactSpace X]
    (B : CountableWeakBase X) (f : X → Y) (hf : Continuous f) (ho : IsOpenMap f)
    (y : Y) (r : ℕ → X → ℕ)
    (hr : ∀ x, Monotone (fun n => r n x))
    (hsep : ∀ z : Y, z ≠ y → ∃ n, ∃ x : X,
      f x = z ∧ x ∉ closure (SourceRanks B (f ⁻¹' {y}) (r n))) :
    ∃ D : ℕ → Set X, (∀ n, IsClosed (D n)) ∧ Antitone D ∧
      (∀ n, f ⁻¹' {y} ⊆ D n) ∧
      (∀ x, (∀ n, x ∈ D n) → f x = y) ∧
      ∀ n, Stationary (f ⁻¹' {y}) (D n) := by
  let C (n : ℕ) := closure (SourceRanks B (f ⁻¹' {y}) (r n))
  have hF : ∀ n, f ⁻¹' {y} ⊆ C n := fun n x hx =>
    subset_closure (mem_iUnion₂.mpr ⟨x,hx,B.center _ _⟩)
  apply one_point_per_fiber_envelopes B f hf ho y C (fun _ => isClosed_closure) ?_ hF ?_ hsep
  · intro n m hnm
    apply closure_mono
    intro x hx
    obtain ⟨z,hz,hxz⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨z,hz,B.mono z (hr z hnm) hxz⟩
  · intro n
    apply (stationary_iff_hit B _ _ (hF n)).mpr
    intro x hx g hg
    obtain ⟨N,hN⟩ := eventually_atTop.mp
      (weakset_sequential B.toWeakBase x _ ⟨r n x,rfl⟩ g hg)
    exact ⟨g N,⟨N,rfl⟩,subset_closure (mem_iUnion₂.mpr ⟨x,hx,hN N le_rfl⟩)⟩

#print axioms closed_selection_subseq
#print axioms upper_rank_eventual
#print axioms one_point_per_fiber_envelopes
#print axioms one_point_rank_envelopes
end UpperRankRecovery
