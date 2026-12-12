import VariableRankRecovery

namespace CompactFiberStationarity
open Set Filter Topology WeakBaseTransfer VariableRankRecovery IsolatedLiftRecovery
universe u v
variable {X : Type u} [TopologicalSpace X]
variable {Y : Type v} [TopologicalSpace Y] [T2Space Y]

/-- Range lifts and actual subsequence lifts agree when the limiting image
does not occur in the original sequence. Both index lists are increasing. -/
theorem range_lift_subsequence (f : X → Y) (hf : Continuous f)
    (x : X) (y : Y) (hxy : f x = y) (g : ℕ → Y)
    (hmiss : y ∉ range g) (h : ℕ → X)
    (hh : Tendsto h atTop (𝓝 x)) (hr : ∀ n, f (h n) ∈ range g) :
    ∃ m : ℕ → ℕ, StrictMono m ∧ ∃ l : ℕ → X,
      Tendsto l atTop (𝓝 x) ∧ ∀ n, f (l n) = g (m n) := by
  classical
  have hfg : Tendsto (f ∘ h) atTop (𝓝 y) := by
    rw [← hxy]
    exact hf.continuousAt.tendsto.comp hh
  have step : ∀ J M : ℕ, ∃ j ≥ J, ∃ m ≥ M, f (h j) = g m := by
    intro J M
    let A : Set Y := g '' (↑(Finset.range M) : Set ℕ)
    have hAc : IsClosed A := ((Finset.range M).finite_toSet.image g).isClosed
    have hyA : y ∈ Aᶜ := by
      rintro ⟨k,_,hk⟩
      exact hmiss ⟨k,hk⟩
    obtain ⟨N,hN⟩ := eventually_atTop.mp
      (tendsto_nhds.mp hfg _ hAc.isOpen_compl hyA)
    let j := max J N
    obtain ⟨m,hm⟩ := hr j
    have hmM : M ≤ m := by
      by_contra! hn
      exact hN j (le_max_right _ _) ⟨m,Finset.mem_range.mpr hn,hm⟩
    exact ⟨j,le_max_left _ _,m,hmM,hm.symm⟩
  choose j hj m hm he using step
  let p : ℕ → ℕ × ℕ := Nat.rec (j 0 0,m 0 0)
    (fun _ q => (j (q.1+1) (q.2+1),m (q.1+1) (q.2+1)))
  have hp : ∀ n, f (h (p n).1) = g (p n).2 := by
    intro n
    cases n with
    | zero => exact he 0 0
    | succ n => exact he _ _
  have hj' : StrictMono (fun n => (p n).1) :=
    strictMono_nat_of_lt_succ fun n => hj ((p n).1+1) ((p n).2+1)
  have hm' : StrictMono (fun n => (p n).2) :=
    strictMono_nat_of_lt_succ fun n => hm ((p n).1+1) ((p n).2+1)
  exact ⟨fun n => (p n).2,hm',h ∘ (fun n => (p n).1),
    hh.comp hj'.tendsto_atTop,hp⟩

/-- A set stationary at F meets each noncompact relatively closed subset
of the complement. Relative closedness is expressed as D minus F for a
closed ambient D (the exact subspace closed-set test). -/
def Stationary (F C : Set X) : Prop :=
  ∀ A : Set X, (∃ D : Set X, IsClosed D ∧ A = D \ F) →
    ¬ IsCompact A → (A ∩ C).Nonempty

section Compact
variable [CompactSpace X] [T2Space X]

/-- Actual stationary-set criterion for an entire fiber, not just at a
single point. The closedness of C is imposed in the weak-character theorem. -/
theorem stationary_iff_hit (B : CountableWeakBase X) (F C : Set X)
    (hFC : F ⊆ C) :
    Stationary F C ↔ ∀ x ∈ F, ∀ g : ℕ → X,
      Tendsto g atTop (𝓝 x) → (range g ∩ C).Nonempty := by
  classical
  constructor
  · intro h x hx g hg
    by_contra hn
    have havoid : ∀ n, g n ∉ F := fun n h => hn ⟨g n,⟨n,rfl⟩,hFC h⟩
    have he : range g = insert x (range g) \ F := by
      ext z
      constructor
      · rintro ⟨n,rfl⟩
        exact ⟨Or.inr ⟨n,rfl⟩,havoid n⟩
      · rintro ⟨hz,hnF⟩
        rcases hz with hzx|hz
        · exact False.elim (hnF (hzx.symm ▸ hx))
        · exact hz
    have hnc : ¬ IsCompact (range g) := by
      intro hc
      have hm : x ∈ range g := hc.isClosed.mem_of_tendsto hg
        (Eventually.of_forall fun n => ⟨n,rfl⟩)
      obtain ⟨n,hnx⟩ := hm
      exact havoid n (hnx.symm ▸ hx)
    exact hn (h (range g) ⟨insert x (range g),hg.isCompact_insert_range.isClosed,he⟩ hnc)
  · intro h A hrel hnc
    obtain ⟨D,hD,he⟩ := hrel
    have hnot : ¬ IsClosed A := fun hc => hnc hc.isCompact
    obtain ⟨x,hx,g,hg,hl⟩ := nonclosed_sequence B A hnot
    have hxD : x ∈ D := hD.mem_of_tendsto hl
      (Eventually.of_forall fun n => by
        have hm := hg n
        rw [he] at hm
        exact hm.1)
    have hxF : x ∈ F := by
      by_contra hn
      exact hx (he.symm ▸ ⟨hxD,hn⟩)
    obtain ⟨z,⟨n,rfl⟩,hz⟩ := h x hxF g hl
    exact ⟨g n,hg n,hz⟩

omit [T2Space X] in
theorem compact_closed_nested_cofinal (C : ℕ → Set X)
    (hc : ∀ n, IsClosed (C n)) (ha : Antitone C)
    (U : Set X) (hU : IsOpen U)
    (hlim : ∀ x, (∀ n, x ∈ C n) → x ∈ U) :
    ∃ n, C n ⊆ U := by
  classical
  by_contra! hn
  let D (n : ℕ) := C n ∩ Uᶜ
  have hne : ∀ n, (D n).Nonempty := by
    intro n
    obtain ⟨x,hx,hxu⟩ := not_subset.mp (hn n)
    exact ⟨x,hx,hxu⟩
  have hdc : ∀ n, IsClosed (D n) := fun n => (hc n).inter hU.isClosed_compl
  have hda : ∀ n, D (n+1) ⊆ D n :=
    fun n _ hx => ⟨ha (Nat.le_succ n) hx.1,hx.2⟩
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    D hda hne (hdc 0).isCompact hdc
  have hxD := mem_iInter.mp hx
  exact (hxD 0).2 (hlim x (fun n => (hxD n).1))

/-- Exact compact-source reduction to countable weak character of each
fiber (closed stationary sets). Both directions use the actual weak-base
definition, not ordinary neighborhoods or finite hitting sets. -/
theorem compact_fiber_weak_character_iff (B : CountableWeakBase X)
    (f : X → Y) (hf : Continuous f) (hcl : IsClosedMap f)
    (hs : Function.Surjective f)
    (hq : ∀ U : Set Y, IsOpen U ↔ IsOpen (f ⁻¹' U)) :
    Nonempty (CountableWeakBase Y) ↔
      ∃ C : Y → ℕ → Set X,
        (∀ y n, IsClosed (C y n)) ∧
        (∀ y, Antitone (C y)) ∧
        (∀ y n, f ⁻¹' {y} ⊆ C y n) ∧
        (∀ y x, (∀ n, x ∈ C y n) → f x = y) ∧
        ∀ y n, Stationary (f ⁻¹' {y}) (C y n) := by
  classical
  constructor
  · rintro ⟨D⟩
    let C (y : Y) (n : ℕ) := f ⁻¹' closure (D.sets y n)
    have hC : ∀ y n, f ⁻¹' {y} ⊆ C y n := by
      intro y n x hx
      change f x = y at hx
      change f x ∈ closure (D.sets y n)
      rw [hx]
      exact subset_closure (D.center y n)
    refine ⟨C,fun y n => isClosed_closure.preimage hf,
      fun y n m hnm => preimage_mono (closure_mono (D.mono y hnm)),hC,?_,?_⟩
    · intro y x hx
      by_contra hn
      obtain ⟨V,U,hV,hU,hxV,hyU,hdis⟩ := t2_separation hn
      obtain ⟨n,hnU⟩ := (D.open_iff _).mp hU y hyU
      have hsub : D.sets y n ⊆ Vᶜ :=
        fun z hz hzV => (Set.disjoint_left.mp hdis) hzV (hnU hz)
      exact (closure_minimal hsub hV.isClosed_compl (hx n)) hxV
    · intro y n
      apply (stationary_iff_hit B _ _ (hC y n)).mpr
      intro x hx g hg
      have he : f x = y := hx
      have hfg : Tendsto (f ∘ g) atTop (𝓝 y) := by
        rw [← he]
        exact hf.continuousAt.tendsto.comp hg
      obtain ⟨N,hN⟩ := eventually_atTop.mp
        (weakset_sequential D.toWeakBase y _ ⟨n,rfl⟩ _ hfg)
      exact ⟨g N,⟨N,rfl⟩,subset_closure (hN N le_rfl)⟩
  · rintro ⟨C,hc,ha,hcontain,hinter,hstat⟩
    let W (y : Y) (n : ℕ) := f '' C y n
    apply observed_weak_base B f hf hq W
    · intro y n
      obtain ⟨x,hx⟩ := hs y
      exact ⟨x,hcontain y n hx,hx⟩
    · intro y n m hnm
      exact image_mono (ha y hnm)
    · intro U hU y hy
      obtain ⟨n,hn⟩ := compact_closed_nested_cofinal (C y) (hc y) (ha y)
        (f ⁻¹' U) (hU.preimage hf) (fun x hx => by
          change f x ∈ U
          rw [hinter y x hx]
          exact hy)
      refine ⟨n,?_⟩
      rintro z ⟨x,hx,rfl⟩
      exact hn hx
    · intro y n g hg
      obtain ⟨x,hx,h,hl,hm⟩ := closed_range_lift B f hf hcl hs y g hg
      obtain ⟨z,⟨k,rfl⟩,hz⟩ :=
        (stationary_iff_hit B _ _ (hcontain y n)).mp (hstat y n) x hx h hl
      exact ⟨f (h k),⟨h k,hz,rfl⟩,hm k⟩
end Compact

#print axioms range_lift_subsequence
#print axioms stationary_iff_hit
#print axioms compact_closed_nested_cofinal
#print axioms compact_fiber_weak_character_iff
end CompactFiberStationarity
