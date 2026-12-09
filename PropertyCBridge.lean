import P1004

/-! Exact bridge between the sequence definition of asymptotic property C
and accessibility of the finite-scale Radul obstruction tree. -/
namespace PropertyCBridge
open P1004
set_option autoImplicit false
set_option warningAsError true
universe u

variable (X : Type u) [MetricSpace X]

def PrefixC : Prop :=
  ∀ r : ℕ → ℕ, StrictMono r → ∃ n : ℕ, Good X ((Finset.range (n+1)).image r)

/-- Real-valued requested scales, including all nondecreasing sequences.
Using arbitrary real sequences is equivalent by domination. -/
def AsymptoticC : Prop :=
  ∀ r : ℕ → ℝ, ∃ n : ℕ, ∃ F : ℕ → Set (Set X),
    (∀ i ≤ n, BoundedFamily (F i)) ∧
    (∀ i ≤ n, SeparatedFamily (r i) (F i)) ∧
    (∀ x : X, ∃ i ≤ n, ∃ U ∈ F i, x ∈ U)

theorem prefix_of_accessible (h : Acc (Edge X) (∅ : Finset ℕ)) : PrefixC X := by
  classical
  intro r hr
  by_contra hno
  have hbad : ∀ n : ℕ, ¬ Good X ((Finset.range (n+1)).image r) :=
    fun n hn => hno ⟨n, hn⟩
  let f : ℕ → Finset ℕ := fun n => (Finset.range n).image r
  have he (n : ℕ) : Edge X (f (n+1)) (f n) := by
    refine ⟨r n, ?_, ?_, hbad n⟩
    · intro hm
      obtain ⟨k, hk, heq⟩ := Finset.mem_image.mp hm
      have hk' : k < n := Finset.mem_range.mp hk
      exact (ne_of_lt (hr hk')) heq
    · simp [f, Finset.range_succ, Finset.image_insert]
  exact (WellFounded.wellFounded_iff_no_descending_seq.mp (wf_of_root X h)).false ⟨f, he⟩

theorem accessible_of_prefix (h : PrefixC X) : Acc (Edge X) (∅ : Finset ℕ) := by
  classical
  have hw : WellFounded (MaxEdge X) := by
    apply WellFounded.wellFounded_iff_no_descending_seq.mpr
    constructor
    rintro ⟨f, hf⟩
    have hex : ∀ n, ∃ r : ℕ, (∀ q ∈ f n, q < r) ∧
        f (n+1) = insert r (f n) ∧ ¬ Good X (f (n+1)) := hf
    choose r hr using hex
    have hm : Monotone f := by
      apply monotone_nat_of_le_succ
      intro n
      rw [(hr n).2.1]
      exact Finset.subset_insert _ _
    have hmem (n : ℕ) : r n ∈ f (n+1) := by rw [(hr n).2.1]; simp
    have hs : StrictMono r := by
      apply strictMono_nat_of_lt_succ
      intro n
      exact (hr (n+1)).1 (r n) (hmem n)
    obtain ⟨n, hn⟩ := h r hs
    have hsub : (Finset.range (n+1)).image r ⊆ f (n+1) := by
      intro q hq
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hq
      exact hm (Nat.succ_le_succ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))) (hmem k)
    exact (hr n).2.2 (good_mono X hsub hn)
  obtain ⟨ha, _⟩ := full_rank_le_max_rank X (hw.apply ∅)
  exact ha

theorem prefix_iff_accessible : PrefixC X ↔ Acc (Edge X) (∅ : Finset ℕ) :=
  ⟨accessible_of_prefix X, prefix_of_accessible X⟩

theorem asymptoticC_of_prefix (h : PrefixC X) : AsymptoticC X := by
  classical
  intro r
  have hex (i : ℕ) : ∃ q : ℕ, r i ≤ (q : ℝ) := by
    obtain ⟨q, hq⟩ := exists_nat_gt (r i)
    exact ⟨q, hq.le⟩
  choose q hq using hex
  let s : ℕ → ℕ := Nat.rec (q 0) (fun i prev => max (q (i+1)) (prev+1))
  have hs : StrictMono s := by
    apply strictMono_nat_of_lt_succ
    intro i
    change s i < max (q (i+1)) (s i+1)
    exact (Nat.lt_succ_self _).trans_le (le_max_right _ _)
  have hdom : ∀ (i : ℕ), r i ≤ (Nat.cast (s i) : ℝ) := by
    intro i
    cases i with
    | zero => exact hq 0
    | succ i =>
      have hle : q (i+1) ≤ s (i+1) := le_max_left _ _
      exact (hq (i+1)).trans (by exact_mod_cast hle)
  obtain ⟨n, F, hb, hsep, hc⟩ := h s hs
  refine ⟨n, fun i => F (s i), ?_, ?_, ?_⟩
  · intro i hi
    exact hb (s i) (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hi), rfl⟩)
  · intro i hi U hU V hV hne x hx y hy
    exact (hdom i).trans (hsep (s i)
      (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hi), rfl⟩)
      U hU V hV hne x hx y hy)
  · intro x
    obtain ⟨k, hk, U, hU, hx⟩ := hc x
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
    exact ⟨i, Nat.lt_succ_iff.mp (Finset.mem_range.mp hi), U, hU, hx⟩

theorem prefix_of_asymptoticC (h : AsymptoticC X) : PrefixC X := by
  classical
  intro r hr
  obtain ⟨n, F, hb, hs, hc⟩ := h (fun i => (r i : ℝ))
  let s := (Finset.range (n+1)).image r
  let G : ℕ → Set (Set X) := fun k =>
    if e : ∃ i ≤ n, r i = k then F (Classical.choose e) else ∅
  have hG (i : ℕ) (hi : i ≤ n) : G (r i) = F i := by
    have e : ∃ j ≤ n, r j = r i := ⟨i, hi, rfl⟩
    have he : Classical.choose e = i := hr.injective (Classical.choose_spec e).2
    dsimp [G]
    rw [dif_pos e, he]
  refine ⟨n, G, ?_, ?_, ?_⟩
  · intro k hk
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
    have hi' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [hG i hi']
    exact hb i hi'
  · intro k hk
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
    have hi' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [hG i hi']
    exact hs i hi'
  · intro x
    obtain ⟨i, hi, U, hU, hx⟩ := hc x
    exact ⟨r i, Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hi), rfl⟩,
      U, by rwa [hG i hi], hx⟩

theorem asymptoticC_iff_accessible :
    AsymptoticC X ↔ Acc (Edge X) (∅ : Finset ℕ) :=
  ⟨fun h => accessible_of_prefix X (prefix_of_asymptoticC X h),
    fun h => asymptoticC_of_prefix X (prefix_of_accessible X h)⟩

/-- Reconstruct P1003 from the independently checked P1004 module. -/
theorem P1003_product {Y : Type u} [MetricSpace Y]
    (hX : AsymptoticC X) (hY : AsymptoticC Y) : AsymptoticC (X × Y) := by
  obtain ⟨hp, _⟩ := product_root_bound
    ((asymptoticC_iff_accessible X).mp hX) ((asymptoticC_iff_accessible Y).mp hY)
  exact (asymptoticC_iff_accessible (X × Y)).mpr hp

#print axioms prefix_iff_accessible
#print axioms asymptoticC_iff_accessible
#print axioms P1003_product
end PropertyCBridge
