import CompactFiberStationarity

namespace FiberContactRecovery
open Set Filter Topology WeakBaseTransfer CompactFiberStationarity
universe u v
variable {X : Type u} [TopologicalSpace X] [T2Space X]
variable {Y : Type v} [TopologicalSpace Y]

def Many (f : X → Y) (n : ℕ) : Set Y :=
  {y | ∃ e : Fin n → X, Function.Injective e ∧ ∀ i, f (e i) = y}

/-- Finite, pairwise disjoint lower contacts are stable under openness
of the actual map, not under an arbitrary closed restriction. -/
theorem many_open (f : X → Y) (ho : IsOpenMap f) (n : ℕ) :
    IsOpen (Many f n) := by
  classical
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  obtain ⟨e,he,hy'⟩ := hy
  obtain ⟨U,hU,hdis⟩ := (Set.finite_range e).t2_separation
  let V := ⋂ i : Fin n, f '' U (e i)
  have hVo : IsOpen V := isOpen_iInter_of_finite fun i => ho _ (hU (e i)).2
  have hyV : y ∈ V := mem_iInter.mpr fun i => ⟨e i,(hU (e i)).1,hy' i⟩
  apply mem_of_superset (hVo.mem_nhds hyV)
  intro z hz
  have h := mem_iInter.mp hz
  choose d hd hfd using h
  refine ⟨d,?_,hfd⟩
  intro i j hij
  by_contra hn
  have dis := hdis (show e i ∈ range e from ⟨i,rfl⟩)
    (show e j ∈ range e from ⟨j,rfl⟩) (fun h => hn (he h))
  have hmem : d i ∈ U (e j) := hij.symm ▸ hd j
  exact (Set.disjoint_left.mp dis) (hd i) hmem

omit [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] in
/-- All finite contact levels together detect exactly the infinite fibers. -/
theorem infinite_iff_many (f : X → Y) (y : Y) :
    (f ⁻¹' {y}).Infinite ↔ ∀ n, y ∈ Many f n := by
  classical
  constructor
  · intro h n
    let e := Set.Infinite.natEmbedding (f ⁻¹' {y}) h
    refine ⟨fun i => (e i.val).val,?_,fun i => (e i.val).property⟩
    intro i j he
    exact Fin.ext (e.injective (Subtype.ext he))
  · intro h hfin
    letI : Fintype (f ⁻¹' {y}) := hfin.fintype
    obtain ⟨e,he,hef⟩ := h (Fintype.card (f ⁻¹' {y}) + 1)
    let g : Fin (Fintype.card (f ⁻¹' {y}) + 1) → (f ⁻¹' {y}) :=
      fun i => ⟨e i,hef i⟩
    have hg : Function.Injective g := fun i j hij => he (congrArg Subtype.val hij)
    have hle := Fintype.card_le_of_injective g hg
    simp only [Fintype.card_fin] at hle
    omega

/-- Countably many relative open tests on the infinite-fiber stratum,
combined with finite contacts, isolate y among ALL fibers. -/
theorem contact_countable_isolation (f : X → Y) (ho : IsOpenMap f) (y : Y)
    (hy : (f ⁻¹' {y}).Infinite) (V : ℕ → Set Y)
    (hV : ∀ n, IsOpen (V n)) (hyV : ∀ n, y ∈ V n)
    (hsep : ∀ z : Y, z ≠ y → (f ⁻¹' {z}).Infinite → ∃ n, z ∉ V n) :
    ∃ U : ℕ → Set Y, (∀ n, IsOpen (U n)) ∧ (∀ n, y ∈ U n) ∧
      ∀ z, (∀ n, z ∈ U n) → z = y := by
  refine ⟨fun n => V n ∩ Many f n,fun n => (hV n).inter (many_open f ho n),
    fun n => ⟨hyV n,(infinite_iff_many f y).mp hy n⟩,?_⟩
  intro z hz
  by_contra hn
  obtain ⟨n,hn'⟩ := hsep z hn ((infinite_iff_many f z).mpr fun n => (hz n).2)
  exact hn' (hz n).1

/-- Recover closed stationary envelopes from countable open isolation.
This is ordinary isolation only in this additional contact regime. -/
theorem open_isolation_envelopes [CompactSpace X] [RegularSpace Y]
    (B : CountableWeakBase X) (f : X → Y) (hf : Continuous f) (y : Y)
    (U : ℕ → Set Y) (hU : ∀ n, IsOpen (U n)) (hyU : ∀ n, y ∈ U n)
    (hiso : ∀ z, (∀ n, z ∈ U n) → z = y) :
    ∃ C : ℕ → Set X, (∀ n, IsClosed (C n)) ∧ Antitone C ∧
      (∀ n, f ⁻¹' {y} ⊆ C n) ∧
      (∀ x, (∀ n, x ∈ C n) → f x = y) ∧
      ∀ n, Stationary (f ⁻¹' {y}) (C n) := by
  classical
  choose D hDn hDc hDs using fun n => exists_mem_nhds_isClosed_subset ((hU n).mem_nhds (hyU n))
  let E (n : ℕ) : Set Y := Nat.rec (D 0) (fun n S => S ∩ D (n+1)) n
  have hEn : ∀ n, E n ∈ 𝓝 y := by
    intro n
    induction n with
    | zero => exact hDn 0
    | succ n ih => exact inter_mem ih (hDn (n+1))
  have hEc : ∀ n, IsClosed (E n) := by
    intro n
    induction n with
    | zero => exact hDc 0
    | succ n ih => exact ih.inter (hDc (n+1))
  have hEa : Antitone E := antitone_nat_of_succ_le fun _ => inter_subset_left
  have hEs : ∀ n, E n ⊆ U n := by
    intro n
    cases n with
    | zero => exact hDs 0
    | succ n => exact inter_subset_right.trans (hDs (n+1))
  let C (n : ℕ) := f ⁻¹' E n
  have hF : ∀ n, f ⁻¹' {y} ⊆ C n := by
    intro n x hx
    change f x = y at hx
    change f x ∈ E n
    rw [hx]
    exact mem_of_mem_nhds (hEn n)
  refine ⟨C,fun n => (hEc n).preimage hf,fun n m hnm => preimage_mono (hEa hnm),
    hF,fun x hx => hiso (f x) (fun n => hEs n (hx n)),?_⟩
  intro n
  apply (stationary_iff_hit B _ _ (hF n)).mpr
  intro x hx g hg
  have hfg : Tendsto (f ∘ g) atTop (𝓝 y) := by
    have he : f x = y := hx
    rw [← he]
    exact hf.continuousAt.tendsto.comp hg
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hfg (hEn n))
  exact ⟨g N,⟨N,rfl⟩,hN N le_rfl⟩

#print axioms many_open
#print axioms infinite_iff_many
#print axioms contact_countable_isolation
#print axioms open_isolation_envelopes
end FiberContactRecovery
