import IsolatedLiftRecovery

namespace VariableRankRecovery
open Set Filter Topology WeakBaseTransfer IsolatedLiftRecovery
universe u v
variable {X : Type u} [TopologicalSpace X] [T2Space X]
variable {Y : Type v} [TopologicalSpace Y] [T2Space Y]

def RankImage (B : CountableWeakBase X) (f : X → Y) (H : Set X)
    (r : X → ℕ) : Set Y := ⋃ x ∈ H, f '' B.sets x (r x)

def Hits (f : X → Y) (H : Set X) (g : ℕ → Y) : Prop :=
  ∃ x ∈ H, ∃ h : ℕ → X, Tendsto h atTop (𝓝 x) ∧
    ∀ n, f (h n) ∈ range g

omit [T2Space X] in
/-- A closed surjection from a weakly first countable source lifts the range
of every converging sequence to a sequence at SOME point of its fiber.
The center is not uniform over sequences. -/
theorem closed_range_lift (B : CountableWeakBase X) (f : X → Y)
    (hf : Continuous f) (hcl : IsClosedMap f) (hs : Function.Surjective f)
    (y : Y) (g : ℕ → Y) (hg : Tendsto g atTop (𝓝 y)) :
    Hits f (f ⁻¹' {y}) g := by
  classical
  by_cases hy : y ∈ range g
  · obtain ⟨x,hx⟩ := hs y
    exact ⟨x,hx,fun _ => x,tendsto_const_nhds,fun _ => hx ▸ hy⟩
  let A := f ⁻¹' range g
  have hA : ¬ IsClosed A := by
    intro hc
    have hc' := hcl A hc
    have hm : ∀ n, g n ∈ f '' A := by
      intro n
      obtain ⟨z,hz⟩ := hs (g n)
      exact ⟨z,⟨n,hz.symm⟩,hz⟩
    obtain ⟨z,hz,hzy⟩ := hc'.mem_of_tendsto hg (Eventually.of_forall hm)
    exact hy (hzy ▸ hz)
  obtain ⟨x,hx,h,hh,hlim⟩ := nonclosed_sequence B A hA
  have hfy : f x ∈ insert y (range g) :=
    hg.isCompact_insert_range.isClosed.mem_of_tendsto
      (hf.continuousAt.tendsto.comp hlim)
      (Eventually.of_forall fun n => Or.inr (hh n))
  have hxy : f x = y := by
    rcases hfy with he|he
    · exact he
    · exact False.elim (hx he)
  exact ⟨x,hxy,h,hlim,hh⟩

omit [TopologicalSpace Y] [T2Space Y] in
/-- Actual range incidence, for an arbitrary support and arbitrary ranks.
No finite-support or common-rank assumption is used. -/
theorem rank_image_hits (B : CountableWeakBase X) (f : X → Y)
    (H : Set X) (r : X → ℕ) (g : ℕ → Y) (hh : Hits f H g) :
    (RankImage B f H r ∩ range g).Nonempty := by
  obtain ⟨x,hx,h,hl,hm⟩ := hh
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (weakset_sequential B.toWeakBase x (B.sets x (r x)) ⟨r x,rfl⟩ h hl)
  exact ⟨f (h N),mem_iUnion₂.mpr ⟨x,hx,h N,hN N le_rfl,rfl⟩,hm N⟩

omit [TopologicalSpace Y] [T2Space Y] in
/-- Conversely, hitting the range at EVERY rank assignment implies one
actual lift limit in the support, including infinite supports. Choice of
a different rank at each point is indispensable in this statement. -/
theorem all_rank_images_iff (B : CountableWeakBase X) (f : X → Y)
    (H : Set X) (g : ℕ → Y) :
    Hits f H g ↔ ∀ r : X → ℕ, (RankImage B f H r ∩ range g).Nonempty := by
  classical
  constructor
  · intro h r
    exact rank_image_hits B f H r g h
  · intro ht
    by_contra hn
    have hb : ∀ x : H, ∃ n, B.sets x.val n ⊆ (f ⁻¹' range g)ᶜ := by
      intro x
      apply countable_test_of_no_sequence B x.val (f ⁻¹' range g)
      rintro ⟨h,hh,hlim⟩
      exact hn ⟨x.val,x.property,h,hlim,hh⟩
    choose n hn' using hb
    let r (x : X) := if hx : x ∈ H then n ⟨x,hx⟩ else 0
    obtain ⟨z,hz,hzg⟩ := ht r
    obtain ⟨x,hx,w,hw,rfl⟩ := mem_iUnion₂.mp hz
    have hr : r x = n ⟨x,hx⟩ := by simp [r,hx]
    rw [hr] at hw
    exact (hn' ⟨x,hx⟩ hw) hzg

omit [T2Space X] [TopologicalSpace Y] [T2Space Y] in
theorem rank_image_mono (B : CountableWeakBase X) (f : X → Y)
    (H : Set X) (r s : X → ℕ) (hrs : ∀ x ∈ H, r x ≤ s x) :
    RankImage B f H s ⊆ RankImage B f H r := by
  intro y hy
  obtain ⟨x,hx,w,hw,rfl⟩ := mem_iUnion₂.mp hy
  exact mem_iUnion₂.mpr ⟨x,hx,w,B.mono x (hrs x hx) hw,rfl⟩

omit [T2Space X] [T2Space Y] in
/-- Variable support and variable rank observations recover a genuine weak
base, provided they hit every convergent sequence and are locally cofinal.
The open-set converse uses sequentiality of the source and the quotient test. -/
theorem observed_weak_base (B : CountableWeakBase X) (f : X → Y)
    (hf : Continuous f)
    (hq : ∀ U : Set Y, IsOpen U ↔ IsOpen (f ⁻¹' U))
    (W : Y → ℕ → Set Y)
    (hc : ∀ y n, y ∈ W y n)
    (ha : ∀ y, Antitone (W y))
    (hlocal : ∀ U : Set Y, IsOpen U → ∀ y ∈ U, ∃ n, W y n ⊆ U)
    (hhit : ∀ y n (g : ℕ → Y), Tendsto g atTop (𝓝 y) →
      (W y n ∩ range g).Nonempty) :
    Nonempty (CountableWeakBase Y) := by
  refine ⟨{sets := W, center := hc, mono := ha, open_iff := ?_}⟩
  intro U
  constructor
  · exact hlocal U
  · intro hU
    apply (hq U).mpr
    apply (B.open_iff _).mpr
    intro x hx
    suffices hn : ¬ ∃ g : ℕ → X, (∀ n, g n ∈ (f ⁻¹' U)ᶜ) ∧ Tendsto g atTop (𝓝 x) by
      simpa only [compl_compl] using countable_test_of_no_sequence B x ((f ⁻¹' U)ᶜ) hn
    rintro ⟨g,hg,hlim⟩
    obtain ⟨n,hn⟩ := hU (f x) hx
    obtain ⟨z,hz,hzr⟩ := hhit (f x) n (f ∘ g)
      (hf.continuousAt.tendsto.comp hlim)
    obtain ⟨j,rfl⟩ := hzr
    exact hg j (hn hz)

/-- Exact countable-cofinal rank representation for closed maps. The
forward direction constructs variable ranks from an existing weak base;
the reverse constructs the entire weak base, not just a network. -/
theorem closed_rank_characterization (B : CountableWeakBase X) (f : X → Y)
    (hf : Continuous f) (hcl : IsClosedMap f) (hs : Function.Surjective f)
    (hq : ∀ U : Set Y, IsOpen U ↔ IsOpen (f ⁻¹' U)) :
    Nonempty (CountableWeakBase Y) ↔
      ∃ r : Y → ℕ → X → ℕ,
        (∀ y x, Monotone (fun n => r y n x)) ∧
        ∀ U : Set Y, IsOpen U → ∀ y ∈ U, ∃ n,
          RankImage B f (f ⁻¹' {y}) (r y n) ⊆ U := by
  classical
  constructor
  · rintro ⟨D⟩
    have ht : ∀ (y : Y) (n : ℕ) (x : X), ∃ k,
        f x = y → B.sets x k ⊆ f ⁻¹' D.sets y n := by
      intro y n x
      by_cases hx : f x = y
      · have hn : ¬ ∃ g : ℕ → X,
            (∀ j, g j ∈ (f ⁻¹' D.sets y n)ᶜ) ∧ Tendsto g atTop (𝓝 x) := by
          rintro ⟨g,hg,hlim⟩
          have h : Tendsto (f ∘ g) atTop (𝓝 y) := by
            rw [← hx]
            exact hf.continuousAt.tendsto.comp hlim
          obtain ⟨N,hN⟩ := eventually_atTop.mp
            (weakset_sequential D.toWeakBase y (D.sets y n) ⟨n,rfl⟩ _ h)
          exact hg N (hN N le_rfl)
        obtain ⟨k,hk⟩ := countable_test_of_no_sequence B x _ hn
        exact ⟨k,fun _ => by simpa only [compl_compl] using hk⟩
      · exact ⟨0,fun he => False.elim (hx he)⟩
    choose k hk using ht
    let r (y : Y) (n : ℕ) (x : X) := (Finset.range (n+1)).sup (fun j => k y j x)
    have hr : ∀ y x, Monotone (fun n => r y n x) := by
      intro y x n m hnm
      apply Finset.sup_mono
      exact Finset.range_mono (by omega)
    refine ⟨r,hr,?_⟩
    intro U hU y hy
    obtain ⟨n,hn⟩ := (D.open_iff U).mp hU y hy
    refine ⟨n,?_⟩
    intro z hz
    obtain ⟨x,hx,w,hw,rfl⟩ := mem_iUnion₂.mp hz
    have hkn : k y n x ≤ r y n x :=
      Finset.le_sup (f := fun j => k y j x) (Finset.mem_range.mpr (by omega))
    exact hn (hk y n x hx (B.mono x hkn hw))
  · rintro ⟨r,hr,hlocal⟩
    let W y n := RankImage B f (f ⁻¹' {y}) (r y n)
    apply observed_weak_base B f hf hq W
    · intro y n
      obtain ⟨x,hx⟩ := hs y
      exact mem_iUnion₂.mpr ⟨x,hx,x,B.center x _,hx⟩
    · intro y n m hnm
      exact rank_image_mono B f _ _ _ (fun x _ => hr y x hnm)
    · exact hlocal
    · intro y n g hg
      exact rank_image_hits B f _ _ g (closed_range_lift B f hf hcl hs y g hg)

omit [T2Space Y] in
/-- A countable (or even arbitrary) fixed support need not be finite.
If its rank demands are eventually dominated after enumeration, the
countable functions d+n recover the local weak base directly. The
topological theorem does not assume a countable-character target. -/
theorem dominated_support_weak_base (B : CountableWeakBase X) (f : X → Y)
    (hf : Continuous f)
    (hq : ∀ U : Set Y, IsOpen U ↔ IsOpen (f ⁻¹' U))
    (e : Y → ℕ → X) (he : ∀ y i, f (e y i) = y)
    (d : Y → ℕ → ℕ)
    (hh : ∀ y g, Tendsto g atTop (𝓝 y) → Hits f (range (e y)) g)
    (hdom : ∀ U : Set Y, IsOpen U → ∀ y ∈ U, ∃ N,
      ∀ i ≥ N, B.sets (e y i) (d y i) ⊆ f ⁻¹' U) :
    Nonempty (CountableWeakBase Y) := by
  classical
  let W (y : Y) (n : ℕ) := ⋃ i : ℕ, f '' B.sets (e y i) (d y i + n)
  apply observed_weak_base B f hf hq W
  · intro y n
    exact mem_iUnion.mpr ⟨0,e y 0,B.center _ _,he y 0⟩
  · intro y n m hnm z hz
    obtain ⟨i,w,hw,rfl⟩ := mem_iUnion.mp hz
    exact mem_iUnion.mpr ⟨i,w,B.mono _ (Nat.add_le_add_left hnm _) hw,rfl⟩
  · intro U hU y hy
    obtain ⟨N,hN⟩ := hdom U hU y hy
    have hk : ∀ i : ℕ, ∃ k, B.sets (e y i) k ⊆ f ⁻¹' U := by
      intro i
      apply (B.open_iff _).mp (hU.preimage hf)
      change f (e y i) ∈ U
      rwa [he]
    choose k hk' using hk
    let n := (Finset.range N).sup k
    refine ⟨n,?_⟩
    intro z hz
    obtain ⟨i,w,hw,rfl⟩ := mem_iUnion.mp hz
    by_cases hi : N ≤ i
    · exact hN i hi (B.mono _ (Nat.le_add_right _ _) hw)
    · have hki : k i ≤ n := Finset.le_sup (f := k) (Finset.mem_range.mpr (by omega))
      exact hk' i (B.mono _ (by omega : k i ≤ d y i + n) hw)
  · intro y n g hg
    obtain ⟨x,⟨i,rfl⟩,h,hl,hm⟩ := hh y g hg
    obtain ⟨N,hN⟩ := eventually_atTop.mp
      (weakset_sequential B.toWeakBase (e y i) _ ⟨d y i+n,rfl⟩ h hl)
    exact ⟨f (h N),mem_iUnion.mpr ⟨i,h N,hN N le_rfl,rfl⟩,hm N⟩

#print axioms closed_range_lift
#print axioms all_rank_images_iff
#print axioms observed_weak_base
#print axioms closed_rank_characterization
#print axioms dominated_support_weak_base
end VariableRankRecovery
