import P84CompactCapture

open Set Filter Topology Function
open P84CompactCapture

namespace P84HilbertAddresses

variable {Y Q : Type*} [TopologicalSpace Y] [TopologicalSpace Q]

/-- The foreign-label condition excludes the limiting label, but does not
require injectivity. In a Hausdorff space this is equivalent to the version
for distinct labels, by extraction of a subsequence. -/
def Forced (A : Y → Set Q) (y : Y) (a : Q) : Prop :=
  ∃ (u : ℕ → Y) (v : ℕ → Q),
    (∀ n, u n ≠ y ∧ v n ∈ A (u n)) ∧
      Tendsto u atTop (𝓝 y) ∧ Tendsto v atTop (𝓝 a)

def Hull (A : Y → Set Q) (y : Y) : Set Q :=
  A y ∪ {a | Forced A y a}

def RecoverLimits (A : Y → Set Q) : Prop :=
  ∀ y a, Forced A y a → a ∈ A y

def RecoverOpen (A : Y → Set Q) : Prop :=
  ∀ y a, a ∈ A y → ∀ U : Set Y, IsOpen U → y ∈ U →
    ∃ V : Set Q, IsOpen V ∧ a ∈ V ∧
      ∀ z b, b ∈ V → b ∈ A z → z ∈ U

def DisjointLabels (A : Y → Set Q) : Prop :=
  ∀ y z, y ≠ z → Disjoint (A y) (A z)

def AddressSpec (A : Y → Set Q) : Prop :=
  (∀ y, (A y).Nonempty) ∧ (∀ y, (A y).Countable) ∧
    DisjointLabels A ∧ RecoverOpen A ∧ RecoverLimits A

abbrev AddressSpace (A : Y → Set Q) := ↥(⋃ y, A y)

noncomputable def addressLabel (A : Y → Set Q) (a : AddressSpace A) : Y :=
  Classical.choose (mem_iUnion.mp a.property)

omit [TopologicalSpace Y] [TopologicalSpace Q] in
theorem addressLabel_mem (A : Y → Set Q) (a : AddressSpace A) :
    a.val ∈ A (addressLabel A a) :=
  Classical.choose_spec (mem_iUnion.mp a.property)

omit [TopologicalSpace Y] [TopologicalSpace Q] in
theorem addressLabel_eq {A : Y → Set Q} (hd : DisjointLabels A)
    (a : AddressSpace A) {y : Y} (ha : a.val ∈ A y) :
    addressLabel A a = y := by
  by_contra h
  exact Set.disjoint_left.mp (hd _ _ h) (addressLabel_mem A a) ha

theorem address_continuous {A : Y → Set Q} (ho : RecoverOpen A) :
    Continuous (addressLabel A) := by
  rw [continuous_def]
  intro U hU
  rw [isOpen_iff_mem_nhds]
  intro a ha
  obtain ⟨V, hV, haV, hrec⟩ :=
    ho (addressLabel A a) a.val (addressLabel_mem A a) U hU ha
  apply Filter.mem_of_superset ((hV.preimage continuous_subtype_val).mem_nhds haV)
  intro b hb
  exact hrec (addressLabel A b) b.val hb (addressLabel_mem A b)

theorem address_closed [CompactSpace Q] [FirstCountableTopology Q]
    [FrechetUrysohnSpace Y] {A : Y → Set Q} (hd : DisjointLabels A)
    (hl : RecoverLimits A) :
    IsClosedMap (addressLabel A) := by
  apply closed_if_missing_labels_are_recovered
  intro u y hu hmiss
  obtain ⟨a, φ, hφ, ha⟩ := CompactSpace.tendsto_subseq (fun n => (u n).val)
  have hlab : Tendsto (fun n => addressLabel A (u (φ n))) atTop (𝓝 y) :=
    hu.comp hφ.tendsto_atTop
  have hval : Tendsto (fun n => (u (φ n)).val) atTop (𝓝 a) := ha
  have hamem : a ∈ A y := hl y a
    ⟨fun n => addressLabel A (u (φ n)), fun n => (u (φ n)).val,
      fun n => ⟨hmiss (φ n), addressLabel_mem A (u (φ n))⟩, hlab, hval⟩
  let x : AddressSpace A := ⟨a, mem_iUnion.mpr ⟨y, hamem⟩⟩
  have hx : Tendsto (u ∘ φ) atTop (𝓝 x) := tendsto_subtype_rng.mpr hval
  exact ⟨x, mem_closure_of_tendsto hx
    (Eventually.of_forall fun n => ⟨φ n, rfl⟩), addressLabel_eq hd x hamem⟩

theorem address_presentation [CompactSpace Q] [FirstCountableTopology Q]
    [SecondCountableTopology Q] [TopologicalSpace.MetrizableSpace Q] [FrechetUrysohnSpace Y]
    {A : Y → Set Q} (h : AddressSpec A) :
    Continuous (addressLabel A) ∧ IsClosedMap (addressLabel A) ∧
      Surjective (addressLabel A) ∧
      (∀ y, ((addressLabel A) ⁻¹' {y}).Countable) ∧
      SecondCountableTopology (AddressSpace A) ∧
      TopologicalSpace.MetrizableSpace (AddressSpace A) := by
  obtain ⟨hne, hcount, hd, ho, hl⟩ := h
  refine ⟨address_continuous ho, address_closed hd hl, ?_, ?_, inferInstance, inferInstance⟩
  · intro y
    obtain ⟨a, ha⟩ := hne y
    exact ⟨⟨a, mem_iUnion.mpr ⟨y, ha⟩⟩, addressLabel_eq hd _ ha⟩
  · intro y
    have hm : MapsTo (Subtype.val : AddressSpace A → Q)
        ((addressLabel A) ⁻¹' {y}) (A y) := by
      intro a ha
      have he : addressLabel A a = y := ha
      exact he ▸ addressLabel_mem A a
    exact hm.countable_of_injOn Subtype.val_injective.injOn (hcount y)

/-- Necessity, valid for any embedding into a Hausdorff ambient space;
the ambient embedding need not have closed image. -/
theorem addresses_of_closed_map {X : Type*} [MetricSpace X] [T2Space Q]
    {f : X → Y} {e : X → Q} (hc : Continuous f) (hf : IsClosedMap f)
    (hs : Surjective f) (he : IsEmbedding e)
    (hcount : ∀ y, (f ⁻¹' {y}).Countable) :
    AddressSpec (fun y => e '' (f ⁻¹' {y})) := by
  refine ⟨?_, fun y => (hcount y).image e, ?_, ?_, ?_⟩
  · intro y
    obtain ⟨x, hx⟩ := hs y
    exact ⟨e x, x, hx, rfl⟩
  · intro y z hyz
    apply Set.disjoint_left.mpr
    rintro a ⟨x, hx, rfl⟩ ⟨w, hw, heq⟩
    have h : w = x := he.injective heq
    exact hyz ((show f x = y from hx).symm.trans (h ▸ (show f w = z from hw)))
  · intro y a ha U hU hy
    obtain ⟨x, hx, rfl⟩ := ha
    obtain ⟨V, hV, hEq⟩ := he.isInducing.isOpen_iff.mp (hU.preimage hc)
    have hfx : f x = y := hx
    refine ⟨V, hV, ?_, ?_⟩
    · change x ∈ e ⁻¹' V
      rw [hEq]
      change f x ∈ U
      rwa [hfx]
    · intro z b hb hmem
      obtain ⟨w, hw, rfl⟩ := hmem
      have hwV : w ∈ e ⁻¹' V := hb
      rw [hEq] at hwV
      change f w ∈ U at hwV
      rwa [show f w = z from hw] at hwV
  · intro y a h
    obtain ⟨u, v, hmem, hu, hv⟩ := h
    have hw : ∀ n, ∃ x : X, f x = u n ∧ e x = v n := by
      intro n
      obtain ⟨x, hx, heq⟩ := (hmem n).2
      exact ⟨x, hx, heq⟩
    choose w hwf hwe using hw
    have hfw : Tendsto (f ∘ w) atTop (𝓝 y) := by
      rw [show f ∘ w = u from funext hwf]
      exact hu
    obtain ⟨x, φ, hxy, hφ, hlim⟩ := label_limit_subsequence hf hfw
      (fun n hn => (hmem n).1 ((hwf n).symm.trans hn))
    have h1 : Tendsto (e ∘ (w ∘ φ)) atTop (𝓝 (e x)) :=
      (he.continuous.tendsto x).comp hlim
    have h2 : Tendsto (e ∘ (w ∘ φ)) atTop (𝓝 a) := by
      rw [show e ∘ (w ∘ φ) = v ∘ φ from funext fun n => hwe (φ n)]
      exact hv.comp hφ.tendsto_atTop
    exact ⟨x, hxy, tendsto_nhds_unique h1 h2⟩

/-- The genuinely new diagonal step: for converging foreign row centers,
choose a sequence in the rows whose row indices escape every finite bound.
It uses Frechet-Urysohn, not strong Frechet-Urysohn. -/
theorem escaping_rows [FrechetUrysohnSpace Y] {y : Y}
    (z : ℕ → Y) (R : ℕ → Set Y)
    (hz : Tendsto z atTop (𝓝 y))
    (hrow : ∀ n, z n ∈ closure (R n))
    (havoid : ∀ n, y ∉ closure (R n)) :
    ∃ (u : ℕ → Y) (k : ℕ → ℕ),
      Tendsto u atTop (𝓝 y) ∧ Tendsto k atTop atTop ∧
      ∀ n, u n ∈ R (k n) := by
  let S : Set Y := ⋃ n, R n
  have hzS : ∀ n, z n ∈ closure S := fun n =>
    closure_mono (subset_iUnion R n) (hrow n)
  have hyS : y ∈ closure S :=
    isClosed_closure.mem_of_tendsto hz (Eventually.of_forall hzS)
  obtain ⟨u, hu, ht⟩ := mem_closure_iff_seq_limit.mp hyS
  have hk : ∀ n, ∃ k, u n ∈ R k := fun n => mem_iUnion.mp (hu n)
  choose k hku using hk
  refine ⟨u, k, ht, ?_, hku⟩
  apply tendsto_atTop.2
  intro N
  have hfin : ∀ᶠ n in atTop, ∀ i ∈ Finset.range N, u n ∉ closure (R i) := by
    apply (eventually_all_finset (Finset.range N)).2
    intro i _
    exact ht (isClosed_closure.isOpen_compl.mem_nhds (havoid i))
  filter_upwards [hfin] with n hn
  by_contra h
  exact hn (k n) (Finset.mem_range.mpr (Nat.lt_of_not_ge h)) (subset_closure (hku n))

/-- A closed observation network captures the limit of membership signatures
with a finite family of observations. This is the cardinal-independent
part of the new network route. -/
theorem finite_observation_survives {I : Type*} {C : I → Set Y}
    {u : ℕ → Y} {y : Y} (hu : Tendsto u atTop (𝓝 y))
    (hclosed : ∀ i, IsClosed (C i)) (s : Finset I)
    (a : I → Bool)
    (hstable : ∀ i, ∀ᶠ n in atTop, (u n ∈ C i ↔ a i = true))
    (hcover : ∀ᶠ n in atTop, ∃ i ∈ s, u n ∈ C i) :
    (∃ i ∈ s, a i = true) ∧ ∀ i, a i = true → y ∈ C i := by
  constructor
  · have hh : ∀ᶠ n in atTop, ∀ i ∈ s, (u n ∈ C i ↔ a i = true) :=
      (eventually_all_finset s).2 (fun i _ => hstable i)
    obtain ⟨n, hn⟩ := (hh.and hcover).exists
    obtain ⟨i, hi, hui⟩ := hn.2
    exact ⟨i, hi, (hn.1 i hi).mp hui⟩
  · intro i hi
    exact (hclosed i).mem_of_tendsto hu ((hstable i).mono fun n hn => hn.mpr hi)

#print axioms address_continuous
#print axioms address_closed
#print axioms address_presentation
#print axioms addresses_of_closed_map
#print axioms escaping_rows
#print axioms finite_observation_survives

end P84HilbertAddresses
