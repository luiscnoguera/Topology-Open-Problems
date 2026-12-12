import UpperRankRecovery

namespace JointRankDescent
open Set Filter Topology WeakBaseTransfer CompactFiberStationarity
  VietorisFiberRecovery UpperRankRecovery
universe u v w
variable {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
variable {Y : Type v} [TopologicalSpace Y] [T2Space Y]
variable {P : Type w} [TopologicalSpace P] [CompactSpace P] [T2Space P]

omit [CompactSpace X] [T2Space X] in
/-- The same target sequence is used for every witness. A sequential
neighborhood of the whole q-fiber gives one on the whole f-fiber,
even before closure. -/
theorem upper_transfer_actual (B : CountableWeakBase X) (D : CountableWeakBase P)
    (f : X → Y) (q : P → Y) (hf : Continuous f) (hq : Continuous q)
    (y : Y) (A : Set P) (hA : q ⁻¹' {y} ⊆ A)
    (hstat : Stationary (q ⁻¹' {y}) A) :
    ∃ r : X → ℕ, SourceRanks B (f ⁻¹' {y}) r ⊆ f ⁻¹' FiberContained q A := by
  classical
  have hchoose : ∀ x : f ⁻¹' {y}, ∃ n, B.sets x.val n ⊆ f ⁻¹' FiberContained q A := by
    intro x
    let S := f ⁻¹' FiberContained q A
    have hn : ¬ ∃ g : ℕ → X, (∀ j, g j ∈ Sᶜ) ∧ Tendsto g atTop (𝓝 x.val) := by
      rintro ⟨g,hg,hl⟩
      have he : f x.val = y := x.property
      have hfg : Tendsto (f ∘ g) atTop (𝓝 y) := by
        rw [← he]
        exact hf.continuousAt.tendsto.comp hl
      obtain ⟨N,hN⟩ := eventually_atTop.mp
        (stationary_upper_eventual D q hq y A hA hstat _ hfg)
      exact hg N (hN N le_rfl)
    simpa only [compl_compl] using countable_test_of_no_sequence B x.val Sᶜ hn
  choose n hn using hchoose
  let r (x : X) := if hx : x ∈ f ⁻¹' {y} then n ⟨x,hx⟩ else 0
  refine ⟨r,?_⟩
  intro z hz
  obtain ⟨x,hx,hzx⟩ := mem_iUnion₂.mp hz
  have hxy : f x = y := hx
  have he : r x = n ⟨x,hx⟩ := by simp [r,hxy]
  rw [he] at hzx
  exact hn ⟨x,hx⟩ hzx

/-- A joint test which omits a q-fiber point can be descended without
loss of any exclusion. The transfer works for any compact WFC test
domain P over the SAME target, not just products. -/
theorem closed_test_descent (B : CountableWeakBase X) (D : CountableWeakBase P)
    (f : X → Y) (q : P → Y) (hf : Continuous f) (hq : Continuous q)
    (ho : IsOpenMap q) (y : Y) (A : Set P)
    (hc : IsClosed A) (hA : q ⁻¹' {y} ⊆ A)
    (hstat : Stationary (q ⁻¹' {y}) A) :
    ∃ r : X → ℕ, closure (SourceRanks B (f ⁻¹' {y}) r) ⊆ f ⁻¹' FiberContained q A := by
  obtain ⟨r,hr⟩ := upper_transfer_actual B D f q hf hq y A hA hstat
  exact ⟨r,closure_minimal hr ((fiber_contained_closed q ho A hc).preimage hf)⟩

/-- The exact requested exclusion for every competitor is recovered by
a single countable family of ordinary variable-rank envelopes. -/
theorem countable_joint_descent (B : CountableWeakBase X) (D : CountableWeakBase P)
    (f : X → Y) (q : P → Y) (hf : Continuous f) (hq : Continuous q)
    (ho : IsOpenMap q) (hs : Function.Surjective f)
    (y : Y) (A : ℕ → Set P) (hc : ∀ n, IsClosed (A n))
    (hA : ∀ n, q ⁻¹' {y} ⊆ A n)
    (hstat : ∀ n, Stationary (q ⁻¹' {y}) (A n))
    (hsep : ∀ z : Y, z ≠ y → ∃ n, ∃ p : P, q p = z ∧ p ∉ A n) :
    ∃ r : ℕ → X → ℕ, (∀ x, Monotone (fun n => r n x)) ∧
      ∀ z : Y, z ≠ y → ∃ n, ∃ x : X, f x = z ∧
        x ∉ closure (SourceRanks B (f ⁻¹' {y}) (r n)) := by
  classical
  choose k hk using fun n => closed_test_descent B D f q hf hq ho y (A n)
    (hc n) (hA n) (hstat n)
  let r (n : ℕ) (x : X) := (Finset.range (n+1)).sup (fun i => k i x)
  refine ⟨r,fun x n m hnm => Finset.sup_mono (Finset.range_mono (by omega)),?_⟩
  intro z hzy
  obtain ⟨n,p,hpz,hp⟩ := hsep z hzy
  obtain ⟨x,hxz⟩ := hs z
  refine ⟨n,x,hxz,?_⟩
  intro hx
  have hsub : SourceRanks B (f ⁻¹' {y}) (r n) ⊆
      SourceRanks B (f ⁻¹' {y}) (k n) := by
    intro u hu
    obtain ⟨v,hv,huv⟩ := mem_iUnion₂.mp hu
    have hle : k n v ≤ r n v := Finset.le_sup (f := fun i => k i v)
      (Finset.mem_range.mpr (by omega))
    exact mem_iUnion₂.mpr ⟨v,hv,B.mono v hle huv⟩
  have hm := hk n (closure_mono hsub hx)
  exact hp (hm (hpz.trans hxz.symm))

omit [CompactSpace X] [T2Space X] in
/-- A paired defect with a closed margin and both lifts over one sequence
cannot persist towards y unless its limit is still a pair in that fiber. -/
theorem same_subsequence_pair_limit (f : X → Y) (hf : Continuous f)
    (a b : ℕ → X) (g : ℕ → Y) (m : ℕ → ℕ) (hm : StrictMono m)
    (x x' : X) (y : Y) (hg : Tendsto g atTop (𝓝 y))
    (ha : Tendsto (a ∘ m) atTop (𝓝 x))
    (hb : Tendsto (b ∘ m) atTop (𝓝 x'))
    (he : ∀ n, f (a n) = g n ∧ f (b n) = g n)
    (D : Set (X × X)) (hD : IsClosed D)
    (hd : ∀ n, (a (m n),b (m n)) ∈ D) :
    (x,x') ∈ D ∧ f x = y ∧ f x' = y := by
  have h1 : f ∘ (a ∘ m) = g ∘ m := funext fun n => (he (m n)).1
  have h2 : f ∘ (b ∘ m) = g ∘ m := funext fun n => (he (m n)).2
  have hg' := hg.comp hm.tendsto_atTop
  refine ⟨hD.mem_of_tendsto (ha.prodMk_nhds hb) (Eventually.of_forall hd),?_,?_⟩
  · exact tendsto_nhds_unique (hf.continuousAt.tendsto.comp ha) (h1.symm ▸ hg')
  · exact tendsto_nhds_unique (hf.continuousAt.tendsto.comp hb) (h2.symm ▸ hg')

#print axioms upper_transfer_actual
#print axioms closed_test_descent
#print axioms countable_joint_descent
#print axioms same_subsequence_pair_limit
end JointRankDescent
