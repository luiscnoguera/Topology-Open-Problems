import ClosedSliceRecovery

namespace SliceSelection
open Set Filter Topology WeakBaseTransfer VariableRankRecovery
  CompactFiberStationarity VietorisFiberRecovery BaireIncidenceRecovery ClosedSliceRecovery
universe u v
variable {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
variable {Y : Type v} [TopologicalSpace Y] [T2Space Y]

omit [T2Space X] in
/-- Closed selection by nested constraints: the open coverage windows can
vary, and need not form a local base. A single closed full restriction
satisfies every constraint over its corresponding window. -/
theorem closed_full_selection (f : X → Y) (hf : Continuous f)
    (hs : Function.Surjective f) (E : ℕ → Set X)
    (hE : ∀ n, IsClosed (E n)) (ha : Antitone E)
    (U : ℕ → Set Y) (hU : ∀ n, IsOpen (U n))
    (hcov : ∀ n, U n ⊆ f '' E n) :
    ∃ T : Set X, IsClosed T ∧ f '' T = univ ∧
      ∀ n, T ∩ f ⁻¹' U n ⊆ E n := by
  classical
  let D (n : ℕ) := E n ∪ f ⁻¹' (U n)ᶜ
  let T := ⋂ n, D n
  have hd n : IsClosed (D n) := (hE n).union ((hU n).isClosed_compl.preimage hf)
  refine ⟨T,isClosed_iInter hd,eq_univ_of_forall ?_,?_⟩
  · intro z
    by_contra hn
    have hzero : (f ⁻¹' {z}) ∩ ⋂ n, D n = ∅ := by
      ext x
      constructor
      · intro hx
        exact False.elim (hn ⟨x,hx.2,hx.1⟩)
      · intro hx
        exact False.elim hx
    obtain ⟨s,hs'⟩ := ((isClosed_singleton.preimage hf).isCompact :
      IsCompact (f ⁻¹' {z})).elim_finite_subfamily_closed D hd hzero
    let w := s.filter (fun n => z ∈ U n)
    have hpoint : ∃ x, f x = z ∧ ∀ n ∈ s, x ∈ D n := by
      by_cases hne : w.Nonempty
      · let k := w.max' hne
        have hk : k ∈ w := Finset.max'_mem w hne
        obtain ⟨x,hx,hfx⟩ := hcov k (Finset.mem_filter.mp hk).2
        refine ⟨x,hfx,?_⟩
        intro n hn
        by_cases hu : z ∈ U n
        · have hnk : n ≤ k := Finset.le_max' w n (Finset.mem_filter.mpr ⟨hn,hu⟩)
          exact Or.inl (ha hnk hx)
        · exact Or.inr (by change f x ∉ U n; rwa [hfx])
      · obtain ⟨x,hx⟩ := hs z
        refine ⟨x,hx,?_⟩
        intro n hn
        right
        change f x ∉ U n
        rw [hx]
        intro hu
        exact hne ⟨n,Finset.mem_filter.mpr ⟨hn,hu⟩⟩
    obtain ⟨x,hx,hxs⟩ := hpoint
    have hm : x ∈ (f ⁻¹' {z}) ∩ ⋂ n ∈ s, D n :=
      ⟨hx,mem_iInter₂.mpr hxs⟩
    rw [hs'] at hm
    exact hm
  · intro n x hx
    rcases mem_iInter.mp hx.1 n with he|he
    · exact he
    · exact False.elim (he hx.2)

omit [CompactSpace X] [T2Space X] in
/-- A local map on an open neighborhood of a possible lift limit is
enough; continuity and fiber preservation away from that neighborhood
are unnecessary. -/
theorem local_transport_hits [RegularSpace X]
    (B : CountableWeakBase X) (f : X → Y) (hf : Continuous f)
    (ho : IsOpenMap f) (y : Y) (O : Set X) (hO : IsOpen O)
    (hne : ((f ⁻¹' {y}) ∩ O).Nonempty) (H : Finset X)
    (ht : ∀ x ∈ (f ⁻¹' {y}) ∩ O, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∃ t : X → X, ContinuousOn t U ∧ (∀ z ∈ U, f (t z) = f z) ∧ t x ∈ H)
    (g : ℕ → Y) (hg : Tendsto g atTop (𝓝 y)) :
    Hits f (↑H : Set X) g := by
  obtain ⟨x,hx,h,hl,hm⟩ := open_local_range_hit B f hf ho y O hO hne g hg
  obtain ⟨U,hU,hxU,t,htc,hte,htH⟩ := ht x hx
  obtain ⟨N,hN⟩ := eventually_atTop.mp (tendsto_nhds.mp hl _ hU hxU)
  let m (n : ℕ) := max n N
  have hmt : Tendsto m atTop atTop := tendsto_atTop.mpr fun n =>
    eventually_atTop.mpr ⟨n,fun k hk => hk.trans (le_max_left _ _)⟩
  refine ⟨t x,htH,t ∘ h ∘ m,(htc.continuousAt (hU.mem_nhds hxU)).tendsto.comp
    (hl.comp hmt),?_⟩
  intro n
  change f (t (h (m n))) ∈ range g
  rw [hte _ (hN _ (le_max_right _ _))]
  exact hm (m n)

/-- Local transport from one window into finitely many marks recovers
the entire stationary fiber condition, not only a lifted sequence. -/
theorem local_transport_envelopes [RegularSpace X]
    (B : CountableWeakBase X) (f : X → Y) (hf : Continuous f)
    (ho : IsOpenMap f) (y : Y) (O : Set X) (hO : IsOpen O)
    (hne : ((f ⁻¹' {y}) ∩ O).Nonempty) (H : Finset X)
    (hH : ∀ x ∈ H, f x = y)
    (ht : ∀ x ∈ (f ⁻¹' {y}) ∩ O, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∃ t : X → X, ContinuousOn t U ∧ (∀ z ∈ U, f (t z) = f z) ∧ t x ∈ H) :
    ∃ C : ℕ → Set X, (∀ n, IsClosed (C n)) ∧ Antitone C ∧
      (∀ n, f ⁻¹' {y} ⊆ C n) ∧
      (∀ x, (∀ n, x ∈ C n) → f x = y) ∧
      ∀ n, Stationary (f ⁻¹' {y}) (C n) := by
  exact finite_hits_envelopes B f hf y H hH
    (fun g hg => local_transport_hits B f hf ho y O hO hne H ht g hg)

#print axioms closed_full_selection
#print axioms local_transport_hits
#print axioms local_transport_envelopes
end SliceSelection
