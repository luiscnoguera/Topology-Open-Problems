import UpperRankRecovery

namespace ClosedSliceRecovery
open Set Filter Topology WeakBaseTransfer VariableRankRecovery
  CompactFiberStationarity VietorisFiberRecovery
universe u v
variable {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
variable {Y : Type v} [TopologicalSpace Y] [T2Space Y]

/-- A decreasing sequence of closed slices, each covering a sequential
neighborhood, supplies actual limits in the intersection of their traces.
This does not require openness of any restricted map. -/
theorem nested_slice_hits (B : CountableWeakBase X) (f : X → Y)
    (hf : Continuous f) (y : Y) (T : ℕ → Set X)
    (hc : ∀ n, IsClosed (T n)) (ha : Antitone T)
    (hcover : ∀ n (g : ℕ → Y), Tendsto g atTop (𝓝 y) →
      ∀ᶠ j in atTop, g j ∈ f '' T n)
    (g : ℕ → Y) (hg : Tendsto g atTop (𝓝 y)) :
    Hits f ((f ⁻¹' {y}) ∩ ⋂ n, T n) g := by
  classical
  letI : SeqCompactSpace X := weak_compact_seqcompact B
  have he : ∀ n : ℕ, ∃ m ≥ n, ∃ x ∈ T n, f x = g m := by
    intro n
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hcover n g hg)
    obtain ⟨x,hx,heq⟩ := hN (max n N) (le_max_right _ _)
    exact ⟨max n N,le_max_left _ _,x,hx,heq⟩
  choose m hm h hh hfh using he
  have hmt : Tendsto m atTop atTop := tendsto_atTop.mpr fun n =>
    eventually_atTop.mpr ⟨n,fun k hk => hk.trans (hm k)⟩
  obtain ⟨x,k,hk,hl⟩ := SeqCompactSpace.tendsto_subseq h
  have heq : f ∘ (h ∘ k) = g ∘ (m ∘ k) := funext fun n => hfh (k n)
  have hfy : Tendsto (f ∘ (h ∘ k)) atTop (𝓝 y) := by
    rw [heq]
    exact hg.comp (hmt.comp hk.tendsto_atTop)
  have hxy : f x = y := tendsto_nhds_unique (hf.continuousAt.tendsto.comp hl) hfy
  have hxT : x ∈ ⋂ n, T n := by
    apply mem_iInter.mpr
    intro n
    apply (hc n).mem_of_tendsto hl
    filter_upwards [hk.tendsto_atTop.eventually (eventually_ge_atTop n)] with j hj
    exact ha hj (hh (k j))
  exact ⟨x,⟨hxy,hxT⟩,h ∘ k,hl,fun j => ⟨m (k j),(hfh (k j)).symm⟩⟩

/-- Finite actual range-limit support yields saturated closed stationary
envelopes, with all quantifiers of the ambient fiber condition. -/
theorem finite_hits_envelopes [RegularSpace X] (B : CountableWeakBase X)
    (f : X → Y) (hf : Continuous f) (y : Y) (H : Finset X)
    (hH : ∀ x ∈ H, f x = y)
    (hhit : ∀ g : ℕ → Y, Tendsto g atTop (𝓝 y) → Hits f (↑H : Set X) g) :
    ∃ C : ℕ → Set X, (∀ n, IsClosed (C n)) ∧ Antitone C ∧
      (∀ n, f ⁻¹' {y} ⊆ C n) ∧
      (∀ x, (∀ n, x ∈ C n) → f x = y) ∧
      ∀ n, Stationary (f ⁻¹' {y}) (C n) := by
  classical
  let D (n : ℕ) := ⋃ x ∈ (↑H : Set X), closure (B.sets x n)
  let C (n : ℕ) := f ⁻¹' (f '' D n)
  have hD (n : ℕ) : IsClosed (D n) :=
    H.finite_toSet.isClosed_biUnion fun _ _ => isClosed_closure
  have hDa : Antitone D := by
    intro n m hnm z hz
    obtain ⟨x,hx,hz'⟩ := mem_iUnion₂.mp hz
    exact mem_iUnion₂.mpr ⟨x,hx,closure_mono (B.mono x hnm) hz'⟩
  obtain ⟨w,hw,_,_,_⟩ := hhit (fun _ => y) tendsto_const_nhds
  have hF : ∀ n, f ⁻¹' {y} ⊆ C n := by
    intro n z hz
    change f z = y at hz
    exact ⟨w,mem_iUnion₂.mpr ⟨w,hw,subset_closure (B.center _ _)⟩,
      (hH _ hw).trans hz.symm⟩
  refine ⟨C,fun n => ((hD n).isCompact.image hf).isClosed.preimage hf,
    fun n m hnm => preimage_mono (image_mono (hDa hnm)),hF,?_,?_⟩
  · intro z hz
    by_contra hn
    have hU : IsOpen (f ⁻¹' ({f z} : Set Y)ᶜ) := isOpen_compl_singleton.preimage hf
    have hchoose : ∀ x : H, ∃ n, closure (B.sets x.val n) ⊆ f ⁻¹' ({f z} : Set Y)ᶜ := by
      intro x
      have hxU : x.val ∈ f ⁻¹' ({f z} : Set Y)ᶜ := by
        change f x.val ≠ f z
        rw [hH _ x.property]
        exact Ne.symm hn
      obtain ⟨V,hVn,hVc,hVU⟩ := exists_mem_nhds_isClosed_subset (hU.mem_nhds hxU)
      have hxV : x.val ∈ interior V := mem_interior_iff_mem_nhds.mpr hVn
      obtain ⟨n,hnV⟩ := (B.open_iff _).mp isOpen_interior x.val hxV
      exact ⟨n,(closure_minimal (hnV.trans interior_subset) hVc).trans hVU⟩
    choose n hn' using hchoose
    obtain ⟨u,hu,hfu⟩ := hz (H.attach.sup n)
    obtain ⟨x,hx,hux⟩ := mem_iUnion₂.mp hu
    have hle : n ⟨x,hx⟩ ≤ H.attach.sup n := Finset.le_sup (f := n) (by simp)
    exact (hn' ⟨x,hx⟩ (closure_mono (B.mono x hle) hux)) hfu
  · intro n
    apply (stationary_iff_hit B _ _ (hF n)).mpr
    intro z hz g hg
    have hfg : Tendsto (f ∘ g) atTop (𝓝 y) := by
      have he : f z = y := hz
      rw [← he]
      exact hf.continuousAt.tendsto.comp hg
    obtain ⟨w,hw,h,hl,hm⟩ := hhit _ hfg
    obtain ⟨N,hN⟩ := eventually_atTop.mp
      (weakset_sequential B.toWeakBase w _ ⟨n,rfl⟩ h hl)
    obtain ⟨j,hj⟩ := hm N
    exact ⟨g j,⟨j,rfl⟩,h N,mem_iUnion₂.mpr ⟨w,hw,subset_closure (hN N le_rfl)⟩,hj.symm⟩

/-- A finite trace of nested slices is sufficient for the full ambient
fiber condition, not merely a pointwise network in the target. -/
theorem nested_finite_slice_envelopes [RegularSpace X]
    (B : CountableWeakBase X) (f : X → Y) (hf : Continuous f)
    (y : Y) (T : ℕ → Set X) (hc : ∀ n, IsClosed (T n)) (ha : Antitone T)
    (hcover : ∀ n (g : ℕ → Y), Tendsto g atTop (𝓝 y) →
      ∀ᶠ j in atTop, g j ∈ f '' T n)
    (hfin : ((f ⁻¹' {y}) ∩ ⋂ n, T n).Finite) :
    ∃ C : ℕ → Set X, (∀ n, IsClosed (C n)) ∧ Antitone C ∧
      (∀ n, f ⁻¹' {y} ⊆ C n) ∧
      (∀ x, (∀ n, x ∈ C n) → f x = y) ∧
      ∀ n, Stationary (f ⁻¹' {y}) (C n) := by
  classical
  apply finite_hits_envelopes B f hf y hfin.toFinset
  · intro x hx
    exact (hfin.mem_toFinset.mp hx).1
  · intro g hg
    simpa only [Set.Finite.coe_toFinset] using nested_slice_hits B f hf y T hc ha hcover g hg

/-- One closed slice is the constant-family case. -/
theorem finite_slice_envelopes [RegularSpace X]
    (B : CountableWeakBase X) (f : X → Y) (hf : Continuous f)
    (y : Y) (T : Set X) (hc : IsClosed T)
    (hcover : ∀ (g : ℕ → Y), Tendsto g atTop (𝓝 y) →
      ∀ᶠ j in atTop, g j ∈ f '' T)
    (hfin : ((f ⁻¹' {y}) ∩ T).Finite) :
    ∃ C : ℕ → Set X, (∀ n, IsClosed (C n)) ∧ Antitone C ∧
      (∀ n, f ⁻¹' {y} ⊆ C n) ∧
      (∀ x, (∀ n, x ∈ C n) → f x = y) ∧
      ∀ n, Stationary (f ⁻¹' {y}) (C n) := by
  apply nested_finite_slice_envelopes B f hf y (fun _ => T) (fun _ => hc)
    (fun _ _ _ => Subset.rfl) (fun _ => hcover)
  apply hfin.subset
  intro x hx
  exact ⟨hx.1,mem_iInter.mp hx.2 0⟩

/-- Simultaneous lifting in two windows, with a single subsequence of the
image indices. No topological assumption on the fiber product is used. -/
theorem synchronized_closed_windows (B : CountableWeakBase X)
    (f : X → Y) (hf : Continuous f) (y : Y) (T U : Set X)
    (hT : IsClosed T) (hU : IsClosed U)
    (g : ℕ → Y) (hg : Tendsto g atTop (𝓝 y))
    (ht : ∀ᶠ n in atTop, g n ∈ f '' T)
    (hu : ∀ᶠ n in atTop, g n ∈ f '' U) :
    ∃ x ∈ T ∩ f ⁻¹' {y}, ∃ x' ∈ U ∩ f ⁻¹' {y},
      ∃ m : ℕ → ℕ, StrictMono m ∧
      ∃ a b : ℕ → X, Tendsto a atTop (𝓝 x) ∧ Tendsto b atTop (𝓝 x') ∧
      (∀ n, a n ∈ T ∧ b n ∈ U ∧ f (a n) = g (m n) ∧ f (b n) = g (m n)) := by
  classical
  letI : SeqCompactSpace X := weak_compact_seqcompact B
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ht.and hu)
  have he : ∀ n : ℕ, ∃ a ∈ T, ∃ b ∈ U,
      f a = g (N+n) ∧ f b = g (N+n) := by
    intro n
    obtain ⟨⟨a,ha,hfa⟩,⟨b,hb,hfb⟩⟩ := hN (N+n) (by omega)
    exact ⟨a,ha,b,hb,hfa,hfb⟩
  choose a ha b hb hab using he
  obtain ⟨x,k,hk,hl⟩ := SeqCompactSpace.tendsto_subseq a
  obtain ⟨x',l,hls,hl'⟩ := SeqCompactSpace.tendsto_subseq (b ∘ k)
  let m (n : ℕ) := N + k (l n)
  have hm : StrictMono m := fun i j hij => Nat.add_lt_add_left (hk (hls hij)) _
  have hla : Tendsto (a ∘ k ∘ l) atTop (𝓝 x) := hl.comp hls.tendsto_atTop
  have hfa : Tendsto (f ∘ (a ∘ k ∘ l)) atTop (𝓝 y) := by
    have eq : f ∘ (a ∘ k ∘ l) = g ∘ m := funext fun n => (hab (k (l n))).1
    rw [eq]
    exact hg.comp hm.tendsto_atTop
  have hfb : Tendsto (f ∘ ((b ∘ k) ∘ l)) atTop (𝓝 y) := by
    have eq : f ∘ ((b ∘ k) ∘ l) = g ∘ m := funext fun n => (hab (k (l n))).2
    rw [eq]
    exact hg.comp hm.tendsto_atTop
  refine ⟨x,⟨hT.mem_of_tendsto hla (Eventually.of_forall fun n => ha (k (l n))),
      tendsto_nhds_unique (hf.continuousAt.tendsto.comp hla) hfa⟩,
    x',⟨hU.mem_of_tendsto hl' (Eventually.of_forall fun n => hb (k (l n))),
      tendsto_nhds_unique (hf.continuousAt.tendsto.comp hl') hfb⟩,
    m,hm,a ∘ k ∘ l,(b ∘ k) ∘ l,hla,hl',?_⟩
  exact fun n => ⟨ha (k (l n)),hb (k (l n)),(hab (k (l n))).1,(hab (k (l n))).2⟩

#print axioms nested_slice_hits
#print axioms finite_hits_envelopes
#print axioms nested_finite_slice_envelopes
#print axioms finite_slice_envelopes
#print axioms synchronized_closed_windows
end ClosedSliceRecovery
