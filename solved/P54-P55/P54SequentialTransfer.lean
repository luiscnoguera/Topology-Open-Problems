import P56P57Certificates
import P53RectangularClosure

namespace SequentialTransfer
open Set Topology Filter TestSpaceCertificates DirectSplitting
universe u
variable {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z]
  [DiscreteTopology Z]

def LocalSeq (f : C(Y,Z)) (g : ℕ → C(Y,Z)) : Prop :=
  ∀ y : Y, ∃ V : Set Y, IsOpen V ∧ y ∈ V ∧
    ∃ N : ℕ, ∀ n ≥ N, ∀ z ∈ V, g n z = f y

/-- Select finitely many entries of a countable family, then diagonalize. -/
theorem countable_fip {M I : Type u} (B : Set M) (p : I → Set M)
    (h : FIP B p) (q : ℕ → I) :
    ∃ g : ℕ → M, (∀ n, g n ∈ B) ∧ ∀ j n, j ≤ n → g n ∈ p (q j) := by
  classical
  have hs : ∀ n : ℕ, ∃ g ∈ B, ∀ j ≤ n, g ∈ p (q j) := by
    intro n
    obtain ⟨g,hg,hL⟩ := h ((List.range (n+1)).map q)
    refine ⟨g,hg,?_⟩
    intro j hj
    exact hL (q j) (List.mem_map.mpr ⟨j,List.mem_range.mpr (by omega),rfl⟩)
  choose g hg hq using hs
  exact ⟨g,hg,fun j n hj => hq n j hj⟩

/-- In a discrete range, a countable domain base compresses the simultaneous
rectangular choice into countably many of the original tests. -/
theorem rectangular_to_seq (base : ℕ → Set Y)
    (ho : ∀ n, IsOpen (base n))
    (hb : ∀ y V, IsOpen V → y ∈ V → ∃ n, y ∈ base n ∧ base n ⊆ V)
    (B : Set C(Y,Z)) (f : C(Y,Z))
    (hf : f ∈ D (Concrete Y Z) B) :
    ∃ g : ℕ → C(Y,Z), (∀ n, g n ∈ B) ∧ LocalSeq f g := by
  classical
  obtain ⟨p,hp,hF⟩ := hf
  by_cases hY : Nonempty Y
  · let y0 : Y := Classical.choice hY
    let i (y : Y) : (Concrete Y Z).Test f :=
      ⟨(y,{f y}),isOpen_discrete _,by simp⟩
    have ha : ∀ y : Y, ∃ V : Set Y, IsOpen V ∧ y ∈ V ∧
        p (i y) = Rect Y Z V {f y} := fun y => (hp (i y)).1
    choose V hV hy hR using ha
    let good (n : ℕ) : Prop := ∃ y : Y, y ∈ base n ∧ base n ⊆ V y
    let pick (n : ℕ) : Y :=
      if h : good n then Classical.choose h else y0
    have hPick (n : ℕ) (h : good n) :
        pick n ∈ base n ∧ base n ⊆ V (pick n) := by
      simp only [pick,dif_pos h]
      exact Classical.choose_spec h
    obtain ⟨g,hg,ht⟩ := countable_fip B p hF (fun n => i (pick n))
    refine ⟨g,hg,?_⟩
    intro y
    obtain ⟨j,hjy,hjV⟩ := hb y (V y) (hV y) (hy y)
    have hj : good j := ⟨y,hjy,hjV⟩
    have hsub := (hPick j hj).2
    have hc : f ∈ Rect Y Z (V (pick j)) {f (pick j)} := by
      rw [← hR]
      exact (hp (i (pick j))).2
    have he : f y = f (pick j) := hc y (hsub hjy)
    refine ⟨base j,ho j,hjy,j,?_⟩
    intro n hn z hz
    have hr : g n ∈ Rect Y Z (V (pick j)) {f (pick j)} := by
      rw [← hR]
      exact ht j n hn
    exact (show g n z = f (pick j) from hr z (hsub hz)).trans he.symm
  · obtain ⟨g,hg,_⟩ := hF []
    exact ⟨fun _ => g,fun _ => hg,fun y => False.elim (hY ⟨y⟩)⟩

theorem finite_threshold {I : Type u} (N : I → ℕ) (L : List I) :
    ∃ m : ℕ, ∀ i ∈ L, N i ≤ m := by
  induction L with
  | nil => exact ⟨0,by simp⟩
  | cons i L ih =>
    obtain ⟨m,hm⟩ := ih
    refine ⟨max (N i) m,?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact le_max_left _ _
    · exact (hm j hj).trans (le_max_right _ _)

omit [DiscreteTopology Z] in
theorem seq_to_rectangular (B : Set C(Y,Z)) (f : C(Y,Z))
    (g : ℕ → C(Y,Z)) (hg : ∀ n, g n ∈ B) (hl : LocalSeq f g) :
    f ∈ D (Concrete Y Z) B := by
  classical
  choose V ho hv N hN using hl
  let p (i : (Concrete Y Z).Test f) : Set C(Y,Z) :=
    Rect Y Z (V i.1.1 ∩ f ⁻¹' i.1.2) i.1.2
  refine ⟨p,?_,?_⟩
  · intro i
    refine ⟨⟨_,(ho i.1.1).inter (i.2.1.preimage f.continuous),
      ⟨hv i.1.1,i.2.2⟩,rfl⟩,?_⟩
    intro z hz
    exact hz.2
  · intro L
    obtain ⟨m,hm⟩ := finite_threshold (fun i : (Concrete Y Z).Test f => N i.1.1) L
    refine ⟨g m,hg m,?_⟩
    intro i hi z hz
    rw [hN i.1.1 m (hm i hi) z hz.1]
    exact i.2.2

/-- The full fixed-set comparison uses saturation, not equality of an
individual sequential step with topological closure. -/
theorem natural_closed_iff_local_sequences (base : ℕ → Set Y)
    (ho : ∀ n, IsOpen (base n))
    (hb : ∀ y V, IsOpen V → y ∈ V → ∃ n, y ∈ base n ∧ base n ⊆ V)
    (B : Set C(Y,Z)) :
    (Natural (Concrete Y Z)).IsOpen Bᶜ ↔
      ∀ f : C(Y,Z), ∀ g : ℕ → C(Y,Z),
        (∀ n, g n ∈ B) → LocalSeq f g → f ∈ B := by
  rw [closed_test]
  constructor
  · intro h f g hg hl
    exact h (seq_to_rectangular B f g hg hl)
  · intro h f hf
    obtain ⟨g,hg,hl⟩ := rectangular_to_seq base ho hb B f hf
    exact h f g hg hl

omit [DiscreteTopology Z] in
/-- Local eventual constancy implies actual compact-open convergence. -/
theorem local_to_compact (f : C(Y,Z)) (g : ℕ → C(Y,Z))
    (hl : LocalSeq f g) : Tendsto g atTop (𝓝 f) := by
  classical
  choose V ho hv N hN using hl
  apply ContinuousMap.tendsto_nhds_compactOpen.mpr
  intro K hK W _ hf
  have hcov : K ⊆ ⋃ y : K, V y := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,hv x⟩
  obtain ⟨F,hF⟩ := hK.elim_finite_subcover (fun y : K => V y) (fun y => ho y) hcov
  apply eventually_atTop.mpr
  refine ⟨F.sup (fun y => N y),?_⟩
  intro n hn z hz
  obtain ⟨y,hy⟩ := mem_iUnion.mp (hF hz)
  obtain ⟨hyF,hzV⟩ := mem_iUnion.mp hy
  rw [hN y n ((Finset.le_sup (f := fun y : K => N y) hyF).trans hn) z hzV]
  exact hf y.property

/-- A compact-open convergent sequence is locally eventually constant
for a discrete target when the source has a nested countable local base. -/
theorem compact_to_local (f : C(Y,Z)) (g : ℕ → C(Y,Z))
    (base : Y → ℕ → Set Y) (ho : ∀ y n, IsOpen (base y n))
    (hy : ∀ y n, y ∈ base y n) (hm : ∀ y, Antitone (base y))
    (hb : ∀ y V, IsOpen V → y ∈ V → ∃ n, base y n ⊆ V)
    (hc : Tendsto g atTop (𝓝 f)) : LocalSeq f g := by
  classical
  intro y
  by_contra hfail
  push_neg at hfail
  have hbad : ∀ m : ℕ, ∃ n ≥ m, ∃ z ∈ base y m ∩ f ⁻¹' {f y}, g n z ≠ f y := by
    intro m
    exact hfail _ ((ho y m).inter ((isOpen_discrete _).preimage f.continuous))
      ⟨hy y m,by simp⟩ m
  choose n hn z hz hne using hbad
  have hzconv : Tendsto z atTop (𝓝 y) := by
    apply tendsto_nhds.mpr
    intro V hVo hyV
    obtain ⟨m,hmV⟩ := hb y V hVo hyV
    exact eventually_atTop.mpr ⟨m,fun k hk => hmV (hm y hk (hz k).1)⟩
  have hK : IsCompact (insert y (range z)) := hzconv.isCompact_insert_range
  have hf : MapsTo f (insert y (range z)) {f y} := by
    intro x hx
    rcases hx with rfl | ⟨k,rfl⟩
    · simp
    · exact (hz k).2
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (ContinuousMap.tendsto_nhds_compactOpen.mp hc _ hK _ (isOpen_discrete _) hf)
  exact hne N (hN (n N) (hn N) (Or.inr ⟨N,rfl⟩))

theorem natural_closed_iff_compact_sequences (base : ℕ → Set Y)
    (ho : ∀ n, IsOpen (base n))
    (hb : ∀ y V, IsOpen V → y ∈ V → ∃ n, y ∈ base n ∧ base n ⊆ V)
    (localBase : Y → ℕ → Set Y) (hlo : ∀ y n, IsOpen (localBase y n))
    (hly : ∀ y n, y ∈ localBase y n) (hlm : ∀ y, Antitone (localBase y))
    (hlb : ∀ y V, IsOpen V → y ∈ V → ∃ n, localBase y n ⊆ V)
    (B : Set C(Y,Z)) :
    (Natural (Concrete Y Z)).IsOpen Bᶜ ↔
      ∀ f : C(Y,Z), ∀ g : ℕ → C(Y,Z),
        (∀ n, g n ∈ B) → Tendsto g atTop (𝓝 f) → f ∈ B := by
  rw [natural_closed_iff_local_sequences base ho hb]
  constructor
  · intro h f g hg hc
    exact h f g hg (compact_to_local f g localBase hlo hly hlm hlb hc)
  · intro h f g hg hl
    exact h f g hg (local_to_compact f g hl)

#print axioms countable_fip
#print axioms rectangular_to_seq
#print axioms seq_to_rectangular
#print axioms natural_closed_iff_local_sequences
#print axioms local_to_compact
#print axioms compact_to_local
#print axioms natural_closed_iff_compact_sequences
end SequentialTransfer
