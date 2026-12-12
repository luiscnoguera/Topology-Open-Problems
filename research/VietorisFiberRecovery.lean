import CompactFiberStationarity
import BaireIncidenceRecovery
import Mathlib.Topology.Sequences

namespace VietorisFiberRecovery
open Set Filter Topology WeakBaseTransfer VariableRankRecovery
  CompactFiberStationarity BaireIncidenceRecovery
universe u v
variable {X : Type u} [TopologicalSpace X]
variable {Y : Type v} [TopologicalSpace Y]

def FiberHit (f : X → Y) (C : Set X) : Set Y := f '' C
def FiberContained (f : X → Y) (C : Set X) : Set Y :=
  {y | f ⁻¹' {y} ⊆ C}

/-- Lower and upper Vietoris observations for the actual partition.
These are subbasic inverse-image tests, not a claim that the hyperspace is WFC. -/
theorem fiber_vietoris_open (f : X → Y) (ho : IsOpenMap f)
    (hc : IsClosedMap f) (U : Set X) (hU : IsOpen U) :
    IsOpen (FiberHit f U) ∧ IsOpen (FiberContained f U) := by
  have he : FiberContained f U = (f '' Uᶜ)ᶜ := by
    ext y
    constructor
    · intro hy hbad
      obtain ⟨x,hx,hxy⟩ := hbad
      exact hx (hy hxy)
    · intro hy x hx
      by_contra hn
      exact hy ⟨x,hn,hx⟩
  exact ⟨ho U hU,he ▸ (hc _ hU.isClosed_compl).isOpen_compl⟩

theorem fiber_contained_closed (f : X → Y) (ho : IsOpenMap f)
    (C : Set X) (hC : IsClosed C) : IsClosed (FiberContained f C) := by
  have he : FiberContained f C = (f '' Cᶜ)ᶜ := by
    ext y
    constructor
    · intro hy hbad
      obtain ⟨x,hx,hxy⟩ := hbad
      exact hx (hy hxy)
    · intro hy x hx
      by_contra hn
      exact hy ⟨x,hn,hx⟩
  rw [he]
  exact (ho _ hC.isOpen_compl).isClosed_compl

/-- A compact T1 weakly first-countable space is sequentially compact.
If no subsequence converges, every subset of the range is closed:
a convergent sequence outside one such subset gives a convergent
subsequence of the original sequence by finite-prefix avoidance. -/
theorem weak_compact_seqcompact [CompactSpace X] [T1Space X]
    (B : CountableWeakBase X) : SeqCompactSpace X := by
  classical
  constructor
  intro g hg
  by_contra hn
  have hall : ∀ A : Set X, A ⊆ range g → IsClosed A := by
    intro A hA
    by_contra hc
    obtain ⟨x,hx,h,hh,hl⟩ := IsolatedLiftRecovery.nonclosed_sequence B A hc
    have hstep : ∀ J M : ℕ, ∃ j ≥ J, ∃ m ≥ M, h j = g m := by
      intro J M
      let D := g '' (↑(Finset.range M) : Set ℕ)
      have hD : IsClosed (D ∩ A) :=
        (((Finset.range M).finite_toSet.image g).subset inter_subset_left).isClosed
      obtain ⟨N,hN⟩ := eventually_atTop.mp
        (tendsto_nhds.mp hl _ hD.isOpen_compl (show x ∈ (D ∩ A)ᶜ from fun h => hx h.2))
      let j := max J N
      obtain ⟨m,hm⟩ := hA (hh j)
      have hmM : M ≤ m := by
        by_contra! hbad
        exact hN j (le_max_right _ _) ⟨⟨m,Finset.mem_range.mpr hbad,hm⟩,hh j⟩
      exact ⟨j,le_max_left _ _,m,hmM,hm.symm⟩
    choose j hj m hm he using hstep
    let p : ℕ → ℕ × ℕ := Nat.rec (j 0 0,m 0 0)
      (fun _ q => (j (q.1+1) (q.2+1),m (q.1+1) (q.2+1)))
    have hp : ∀ n, h (p n).1 = g (p n).2 := by
      intro n
      cases n with
      | zero => exact he 0 0
      | succ n => exact he _ _
    have hj' : StrictMono (fun n => (p n).1) :=
      strictMono_nat_of_lt_succ fun n => hj ((p n).1+1) ((p n).2+1)
    have hm' : StrictMono (fun n => (p n).2) :=
      strictMono_nat_of_lt_succ fun n => hm ((p n).1+1) ((p n).2+1)
    have heq : h ∘ (fun n => (p n).1) = g ∘ (fun n => (p n).2) := funext hp
    exact hn ⟨x,mem_univ x,fun n => (p n).2,hm',heq ▸ hl.comp hj'.tendsto_atTop⟩
  have hc : IsCompact (range g) := (hall _ Subset.rfl).isCompact
  have hfin : (range g).Finite := by
    have hdisc : ∀ x ∈ range g, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
        ∀ z ∈ range g, z ∈ U → z = x := by
      intro x hx
      refine ⟨(range g \ {x})ᶜ,(hall _ diff_subset).isOpen_compl,?_,?_⟩
      · simp
      · intro z hz hzu
        by_contra hne
        exact hzu ⟨hz,hne⟩
    choose U ho hU hsep using hdisc
    let V (x : range g) := U x.val x.property
    have hcov : range g ⊆ ⋃ x, V x := fun x hx =>
      mem_iUnion.mpr ⟨⟨x,hx⟩,hU x hx⟩
    obtain ⟨s,hs⟩ := hc.elim_finite_subcover V (fun x => ho x.val x.property) hcov
    apply (s.finite_toSet.image (fun x : range g => x.val)).subset
    intro x hx
    obtain ⟨z,hz,hxz⟩ := mem_iUnion₂.mp (hs hx)
    exact ⟨z,hz,hsep z.val z.property x hx hxz |>.symm⟩
  have he : ∃ x : X, ∃ᶠ n in atTop, g n = x := by
    by_contra! h
    have hb : ∀ x : range g, ∃ N, ∀ n ≥ N, g n ≠ x.val := by
      intro x
      exact eventually_atTop.mp (not_frequently.mp (h x.val))
    choose N hN using hb
    let s := hfin.toFinset
    let t := s.attach.sup (fun x => N ⟨x.val,hfin.mem_toFinset.mp x.property⟩)
    have hgt : g t ∈ s := hfin.mem_toFinset.mpr ⟨t,rfl⟩
    have ht : N ⟨g t,⟨t,rfl⟩⟩ ≤ t := Finset.le_sup
      (f := fun x => N ⟨x.val,hfin.mem_toFinset.mp x.property⟩)
      (s.mem_attach ⟨g t,hgt⟩)
    exact hN ⟨g t,⟨t,rfl⟩⟩ t ht rfl
  obtain ⟨x,hx⟩ := he
  obtain ⟨m,hm,hmm⟩ := extraction_of_frequently_atTop hx
  have heq : g ∘ m = fun _ : ℕ => x := funext hmm
  exact hn ⟨x,mem_univ x,m,hm,heq.symm ▸ tendsto_const_nhds⟩

section Compact
variable [CompactSpace X] [T2Space X] [T2Space Y]

/-- New upper Vietoris recovery: a stationary closed envelope absorbs
whole fibers along every convergent sequence, not only one selected point.
The sequential compactness step controls arbitrary bad selections. -/
theorem stationary_upper_eventual (B : CountableWeakBase X) (f : X → Y)
    (hf : Continuous f) (y : Y) (C : Set X)
    (hF : f ⁻¹' {y} ⊆ C) (hstat : Stationary (f ⁻¹' {y}) C)
    (g : ℕ → Y) (hg : Tendsto g atTop (𝓝 y)) :
    ∀ᶠ n in atTop, g n ∈ FiberContained f C := by
  classical
  letI : SeqCompactSpace X := weak_compact_seqcompact B
  rw [eventually_atTop]
  by_contra! hn
  have hbad : ∀ N : ℕ, ∃ n ≥ N, ∃ x : X, f x = g n ∧ x ∉ C := by
    intro N
    obtain ⟨n,hnN,hnC⟩ := hn N
    obtain ⟨x,hx,hxC⟩ := not_subset.mp hnC
    exact ⟨n,hnN,x,hx,hxC⟩
  choose m hm h hh using hbad
  have hmt : Tendsto m atTop atTop := tendsto_atTop.mpr fun n =>
    eventually_atTop.mpr ⟨n,fun k hk => hk.trans (hm k)⟩
  obtain ⟨x,k,hk,hl⟩ := SeqCompactSpace.tendsto_subseq h
  have heq : f ∘ (h ∘ k) = g ∘ (m ∘ k) :=
    funext fun n => (hh (k n)).1
  have hfy : Tendsto (f ∘ (h ∘ k)) atTop (𝓝 y) := by
    rw [heq]
    exact hg.comp (hmt.comp hk.tendsto_atTop)
  have hxy : f x = y := tendsto_nhds_unique (hf.continuousAt.tendsto.comp hl) hfy
  obtain ⟨z,⟨n,rfl⟩,hz⟩ :=
    (stationary_iff_hit B _ _ hF).mp hstat x hxy (h ∘ k) hl
  exact (hh (k n)).2 hz

/-- Saturated inner core of a stationary closed envelope. Unlike the lower
image saturation, this remains inside the original envelope. -/
theorem saturated_stationary_core (B : CountableWeakBase X) (f : X → Y)
    (hf : Continuous f) (ho : IsOpenMap f) (y : Y) (C : Set X)
    (hc : IsClosed C) (hF : f ⁻¹' {y} ⊆ C)
    (hstat : Stationary (f ⁻¹' {y}) C) :
    let D := f ⁻¹' FiberContained f C
    IsClosed D ∧ f ⁻¹' {y} ⊆ D ∧ D ⊆ C ∧ Stationary (f ⁻¹' {y}) D := by
  have hFD : f ⁻¹' {y} ⊆ f ⁻¹' FiberContained f C := by
    intro x hx
    change f x = y at hx
    change f x ∈ FiberContained f C
    rw [hx]
    exact hF
  refine ⟨(fiber_contained_closed f ho C hc).preimage hf,hFD,?_,?_⟩
  · intro x hx
    exact hx rfl
  · apply (stationary_iff_hit B _ _ hFD).mpr
    intro x hx g hg
    have hfg : Tendsto (f ∘ g) atTop (𝓝 y) := by
      have he : f x = y := hx
      rw [← he]
      exact hf.continuousAt.tendsto.comp hg
    obtain ⟨N,hN⟩ := eventually_atTop.mp (stationary_upper_eventual B f hf y C hF hstat _ hfg)
    exact ⟨g N,⟨N,rfl⟩,hN N le_rfl⟩

omit [CompactSpace X] [T2Space X] in
/-- A finite family of reachable marked centers suffices, even if no
marked point has countable relative pseudocharacter. The maps may vary
with the lift limit, but preserve this same f everywhere. -/
theorem transport_window_hit [RegularSpace X]
    (B : CountableWeakBase X) (f : X → Y) (hf : Continuous f)
    (ho : IsOpenMap f) (y : Y) (O : Set X)
    (hO : IsOpen O) (hne : ((f ⁻¹' {y}) ∩ O).Nonempty)
    (H : Finset X)
    (ht : ∀ x ∈ (f ⁻¹' {y}) ∩ O, ∃ t : X → X, Continuous t ∧
      (∀ z, f (t z) = f z) ∧ t x ∈ H)
    (g : ℕ → Y) (hg : Tendsto g atTop (𝓝 y)) :
    Hits f (↑H : Set X) g := by
  obtain ⟨x,hx,h,hl,hm⟩ := open_local_range_hit B f hf ho y O hO hne g hg
  obtain ⟨t,htc,hte,htH⟩ := ht x hx
  exact ⟨t x,htH,t ∘ h,htc.continuousAt.tendsto.comp hl,
    fun n => by change f (t (h n)) ∈ range g; rw [hte]; exact hm n⟩

/-- Explicit closed stationary envelopes from finitely reachable centers.
The closed images of the individual nested point weak bases are
intersected in the target; their saturated preimages solve the ambient
fiber condition from the previously certified theorem. -/
theorem transport_stationary_envelopes [RegularSpace X]
    (B : CountableWeakBase X) (f : X → Y) (hf : Continuous f)
    (ho : IsOpenMap f) (y : Y) (O : Set X)
    (hO : IsOpen O) (hne : ((f ⁻¹' {y}) ∩ O).Nonempty)
    (H : Finset X) (hH : ∀ x ∈ H, f x = y)
    (ht : ∀ x ∈ (f ⁻¹' {y}) ∩ O, ∃ t : X → X, Continuous t ∧
      (∀ z, f (t z) = f z) ∧ t x ∈ H) :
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
  obtain ⟨x,hx⟩ := hne
  have hne' : ((f ⁻¹' {y}) ∩ O).Nonempty := ⟨x,hx⟩
  obtain ⟨t,htc,hte,htH⟩ := ht x hx
  have hF : ∀ n, f ⁻¹' {y} ⊆ C n := by
    intro n z hz
    change f z = y at hz
    change f z ∈ f '' D n
    exact ⟨t x,mem_iUnion₂.mpr ⟨t x,htH,subset_closure (B.center _ _)⟩,
      (hH _ htH).trans hz.symm⟩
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
    obtain ⟨w,hw,hfw⟩ := hz (H.attach.sup n)
    obtain ⟨x,hx,hwx⟩ := mem_iUnion₂.mp hw
    have hle : n ⟨x,hx⟩ ≤ H.attach.sup n := Finset.le_sup (f := n) (by simp)
    have hwU := hn' ⟨x,hx⟩ (closure_mono (B.mono x hle) hwx)
    exact hwU hfw
  · intro n
    apply (stationary_iff_hit B _ _ (hF n)).mpr
    intro z hz g hg
    have hfg : Tendsto (f ∘ g) atTop (𝓝 y) := by
      have he : f z = y := hz
      rw [← he]
      exact hf.continuousAt.tendsto.comp hg
    obtain ⟨w,hw,h,hl,hm⟩ := transport_window_hit B f hf ho y O hO hne' H ht _ hfg
    obtain ⟨N,hN⟩ := eventually_atTop.mp
      (weakset_sequential B.toWeakBase w _ ⟨n,rfl⟩ h hl)
    obtain ⟨j,hj⟩ := hm N
    refine ⟨g j,⟨j,rfl⟩,?_⟩
    exact ⟨h N,mem_iUnion₂.mpr ⟨w,hw,subset_closure (hN N le_rfl)⟩,hj.symm⟩
end Compact

#print axioms fiber_vietoris_open
#print axioms fiber_contained_closed
#print axioms weak_compact_seqcompact
#print axioms stationary_upper_eventual
#print axioms saturated_stationary_core
#print axioms transport_window_hit
#print axioms transport_stationary_envelopes
end VietorisFiberRecovery
