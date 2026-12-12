import Mathlib

namespace P42OrderedRecovery

open Set Filter Topology

universe u
variable {X : Type u} [LinearOrder X]

def Star (U : Set (Set X)) (A : Set X) : Set X :=
  {x | ∃ V ∈ U, x ∈ V ∧ (V ∩ A).Nonempty}

def RightCofinal (C A : Set X) : Prop := ∀ y ∈ C, ∃ x ∈ A, y ≤ x

def Step (U : Set (Set X)) (a b : X) : Prop :=
  ∃ V ∈ U, a ∈ V ∧ b ∈ V

/-- A finite chain of intersecting convex labels covers the entire interval,
not just the chosen path vertices. -/
theorem interval_of_chain {U : Set (Set X)} (hU : ∀ a : X, ∃ V ∈ U, a ∈ V)
    (hconv : ∀ V ∈ U, V.OrdConnected) {a b : X}
    (h : Relation.ReflTransGen (Step U) a b) :
    ∃ L : Set (Set X), L.Finite ∧ L ⊆ U ∧ uIcc a b ⊆ ⋃₀ L := by
  classical
  induction h with
  | refl =>
    obtain ⟨V,hVU,ha⟩ := hU a
    exact ⟨{V},finite_singleton V,singleton_subset_iff.mpr hVU,by
      simpa [uIcc_self] using (singleton_subset_iff.mpr ha : ({a} : Set X) ⊆ V)⟩
  | @tail b c _ hbc ih =>
    obtain ⟨L,hLf,hLU,hI⟩ := ih
    obtain ⟨V,hVU,hb,hc⟩ := hbc
    refine ⟨insert V L,hLf.insert V,insert_subset hVU hLU,?_⟩
    have hJ := (hconv V hVU).uIcc_subset hb hc
    intro x hx
    rcases uIcc_subset_uIcc_union_uIcc (a := a) (b := b) (c := c) hx with h | h
    · obtain ⟨W,hWL,hxW⟩ := mem_sUnion.mp (hI h)
      exact mem_sUnion.mpr ⟨W,mem_insert_of_mem _ hWL,hxW⟩
    · exact mem_sUnion.mpr ⟨V,mem_insert _ _,hJ h⟩

/-- Without a countable cofinal sequence, a countable exhaustion has
a stage that is already cofinal. -/
theorem cofinal_stage {C : Set X} {B : ℕ → Set X} (hcov : C ⊆ ⋃ n, B n)
    (hbounded : ∀ a : ℕ → X, (∀ n, a n ∈ C) → ∃ y ∈ C, ∀ n, a n < y) :
    ∃ n, RightCofinal C (B n) := by
  classical
  by_contra hf
  push_neg at hf
  unfold RightCofinal at hf
  have hw (n : ℕ) : ∃ y ∈ C, ∀ z ∈ B n, z < y := by
    have h := hf n
    push_neg at h
    exact h
  choose a ha hb using hw
  obtain ⟨y,hy,hyb⟩ := hbounded a ha
  obtain ⟨n,hn⟩ := mem_iUnion.mp (hcov hy)
  exact (not_lt_of_ge (hyb n).le) (hb n y hn)

/-- A convex label that crosses the barrier contains the barrier.
One point star recovers the cofinal tail as soon as one expansion
of a bounded set becomes cofinal. -/
theorem one_star_captures_ray {U : Set (Set X)} {C A : Set X} {y : X}
    (hconv : ∀ V ∈ U, V.OrdConnected) (hbound : ∀ a ∈ A, a < y)
    (hcof : RightCofinal C (Star U A)) :
    C ∩ Ici y ⊆ Star U {y} := by
  rintro x ⟨hx,hyx⟩
  obtain ⟨z,hz,hxz⟩ := hcof x hx
  obtain ⟨V,hVU,hzV,a,haV,haA⟩ := hz
  have hay := (hbound a haA).le
  have hyV := (hconv V hVU).out haV hzV ⟨hay,hyx.trans hxz⟩
  have hxV := (hconv V hVU).out haV hzV ⟨hay.trans hyx,hxz⟩
  exact ⟨V,hVU,hxV,y,hyV,mem_singleton y⟩

theorem restored_band_cover {f : ℕ → X} (hf : StrictMono f)
    (hcof : ∀ x : X, ∃ n, x ≤ f n) :
    Ioi (f 0) ⊆ ⋃ n, Ioo (f n) (f (n+2)) := by
  intro x hx
  let n := Nat.find (hcof x)
  have hn : x ≤ f n := Nat.find_spec (hcof x)
  have hn0 : n ≠ 0 := by
    intro he
    rw [he] at hn
    exact (not_le_of_gt hx) hn
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  have hlt : k < n := by omega
  have hkx : f k < x := lt_of_not_ge (Nat.find_min (hcof x) hlt)
  have hnx : x < f (k+2) := hn.trans_lt (hf (by omega))
  exact mem_iUnion.mpr ⟨k,hkx,hnx⟩

section Topology
variable [TopologicalSpace X] [OrderClosedTopology X]

theorem locallyFinite_bands {f : ℕ → X} (hf : Monotone f)
    (hcof : ∀ x : X, ∃ n, x < f n) :
    LocallyFinite (fun n => Ioo (f n) (f (n+2))) := by
  intro x
  obtain ⟨n,hxn⟩ := hcof x
  refine ⟨Iio (f n),Iio_mem_nhds hxn,(finite_Iio n).subset ?_⟩
  rintro i ⟨y,hy1,hy2⟩
  exact lt_of_not_ge fun hni => (not_lt_of_ge (hf hni)) (hy1.1.trans hy2)

end Topology

-- Exact replays of the successful detector terms.
theorem open_order_band_preimage {Y : Type*} [TopologicalSpace X] [OrderClosedTopology X]
    [TopologicalSpace Y] {f : Y → X} (hf : Continuous f) (a b : X) :
    IsOpen (f ⁻¹' Ioo a b) :=
  IsOpen.preimage hf isOpen_Ioo

theorem finite_contact_subfamily {Y I : Type*} [TopologicalSpace Y]
    {F : I → Set Y} (h : LocallyFinite F) {K : Set Y} (hk : IsCompact K) :
    {i | (F i ∩ K).Nonempty}.Finite :=
  LocallyFinite.finite_nonempty_inter_compact h hk

#print axioms open_order_band_preimage
#print axioms finite_contact_subfamily
#print axioms interval_of_chain
#print axioms cofinal_stage
#print axioms one_star_captures_ray
#print axioms restored_band_cover
#print axioms locallyFinite_bands
end P42OrderedRecovery
