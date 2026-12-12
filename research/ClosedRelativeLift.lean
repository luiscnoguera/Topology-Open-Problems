import IsolatedLiftRecovery
import Mathlib

namespace ClosedRelativeLift
open Set Filter Topology WeakBaseTransfer FiniteLiftCompression IsolatedLiftRecovery
universe u v
variable {X : Type u} [TopologicalSpace X] [T2Space X]
variable {Y : Type v} [TopologicalSpace Y] [T2Space Y]

/-- Closedness replaces compactness of the entire source. A closed-map
obstruction produces a nonclosed selected range; weak first countability
then produces a convergent lift outside the range. -/
theorem closed_relative_lift (B : CountableWeakBase X) (f : X → Y)
    (hf : Continuous f) (hop : IsOpenMap f) (hclosed : IsClosedMap f)
    (x : X) (C : ℕ → Set X) (hc : ∀ n, IsClosed (C n))
    (hi : ∀ n, x ∈ interior (C n)) (ha : Antitone C)
    (hs : ∀ z, f z = f x → (∀ n, z ∈ C n) → z = x)
    (g : ℕ → Y) (hg : Tendsto g atTop (𝓝 (f x))) :
    ∃ l : ℕ → X, Tendsto l atTop (𝓝 x) ∧ ∀ n, ∃ m, f (l n) = g m := by
  classical
  by_cases he : f x ∈ range g
  · obtain ⟨m,hm⟩ := he
    exact ⟨fun _ => x,tendsto_const_nhds,fun _ => ⟨m,hm.symm⟩⟩
  have hchoose : ∀ n, ∃ m ≥ n, ∃ z ∈ C n, f z = g m := by
    intro n
    have ho := hop _ (isOpen_interior : IsOpen (interior (C n)))
    have hm : f x ∈ f '' interior (C n) := ⟨x,hi n,rfl⟩
    obtain ⟨N,hN⟩ := eventually_atTop.mp (tendsto_nhds.mp hg _ ho hm)
    obtain ⟨z,hz,hfz⟩ := hN (max N n) (le_max_left _ _)
    exact ⟨max N n,le_max_right _ _,z,interior_subset hz,hfz⟩
  choose m hm h hh hmap using hchoose
  have hmt : Tendsto m atTop atTop := tendsto_atTop.mpr fun n =>
    eventually_atTop.mpr ⟨n,fun k hk => hk.trans (hm k)⟩
  have hfh : Tendsto (f ∘ h) atTop (𝓝 (f x)) := by
    have eq : f ∘ h = g ∘ m := funext hmap
    rw [eq]
    exact hg.comp hmt
  have hA : ¬ IsClosed (range h) := by
    intro hAc
    have hmem : f x ∈ f '' range h :=
      (hclosed _ hAc).mem_of_tendsto hfh
        (Eventually.of_forall fun n => ⟨h n,⟨n,rfl⟩,rfl⟩)
    obtain ⟨z,⟨j,rfl⟩,hz⟩ := hmem
    exact he ⟨m j,(hmap j).symm.trans hz⟩
  obtain ⟨z,hz,l,hl,hlim⟩ := nonclosed_sequence B (range h) hA
  have htail : ∀ N, ∀ᶠ k in atTop, ∃ j ≥ N, h j = l k := by
    intro N
    let I : Set X := h '' (↑(Finset.range N) : Set ℕ)
    have hI : I.Finite := (Finset.range N).finite_toSet.image h
    have hzI : z ∉ I := by
      rintro ⟨j,_,heq⟩
      exact hz ⟨j,heq⟩
    filter_upwards [tendsto_nhds.mp hlim Iᶜ hI.isClosed.isOpen_compl hzI] with k hk
    obtain ⟨j,hj⟩ := hl k
    refine ⟨j,?_,hj⟩
    by_contra! hbad
    exact hk ⟨j,Finset.mem_range.mpr hbad,hj⟩
  have hzC : ∀ n, z ∈ C n := by
    intro n
    apply (hc n).mem_of_tendsto hlim
    filter_upwards [htail n] with k hk
    obtain ⟨j,hj,heq⟩ := hk
    rw [← heq]
    exact ha hj (hh j)
  have hfl : Tendsto (f ∘ l) atTop (𝓝 (f x)) := by
    apply tendsto_nhds.mpr
    intro U hU hxU
    obtain ⟨N,hN⟩ := eventually_atTop.mp (tendsto_nhds.mp hfh U hU hxU)
    filter_upwards [htail N] with k hk
    obtain ⟨j,hj,heq⟩ := hk
    change f (l k) ∈ U
    rw [← heq]
    exact hN j hj
  have heq : f z = f x := tendsto_nhds_unique (hf.continuousAt.tendsto.comp hlim) hfl
  have hzx : z = x := hs z heq hzC
  refine ⟨l,hzx ▸ hlim,?_⟩
  intro n
  obtain ⟨j,hj⟩ := hl n
  exact ⟨m j,(congrArg f hj).symm.trans (hmap j)⟩

/-- Relative G-delta isolation suffices: the open tests need isolate x only
within its own fiber, not in the ambient source. -/
theorem relative_Gdelta_lift [RegularSpace X]
    (B : CountableWeakBase X) (f : X → Y)
    (hf : Continuous f) (hop : IsOpenMap f) (hclosed : IsClosedMap f)
    (x : X) (U : ℕ → Set X) (ho : ∀ n, IsOpen (U n))
    (hx : ∀ n, x ∈ U n)
    (hs : ∀ z, f z = f x → (∀ n, z ∈ U n) → z = x)
    (g : ℕ → Y) (hg : Tendsto g atTop (𝓝 (f x))) :
    ∃ l : ℕ → X, Tendsto l atTop (𝓝 x) ∧ ∀ n, ∃ m, f (l n) = g m := by
  classical
  have hD : ∀ n, ∃ D : Set X, D ∈ 𝓝 x ∧ IsClosed D ∧ D ⊆ U n :=
    fun n => exists_mem_nhds_isClosed_subset ((ho n).mem_nhds (hx n))
  choose D hDn hDc hDu using hD
  let C : ℕ → Set X := Nat.rec (D 0) (fun n C => C ∩ D (n+1))
  have hc : ∀ n, IsClosed (C n) := by
    intro n
    induction n with
    | zero => exact hDc 0
    | succ n ih => exact ih.inter (hDc (n+1))
  have hn : ∀ n, C n ∈ 𝓝 x := by
    intro n
    induction n with
    | zero => exact hDn 0
    | succ n ih => exact inter_mem ih (hDn (n+1))
  have ha : Antitone C := antitone_nat_of_succ_le fun _ => inter_subset_left
  have hu : ∀ n, C n ⊆ U n := by
    intro n
    cases n with
    | zero => exact hDu 0
    | succ n => exact inter_subset_right.trans (hDu (n+1))
  exact closed_relative_lift B f hf hop hclosed x C hc
    (fun n => mem_interior_iff_mem_nhds.mpr (hn n)) ha
    (fun z he hz => hs z he (fun n => hu n (hz n))) g hg

/-- Full weak-base recovery with actual open, closed, continuous surjections,
without compactness, under one relative G-delta mark in each fiber. -/
theorem relative_Gdelta_weak_base [RegularSpace X]
    (B : CountableWeakBase X) (f : X → Y)
    (hf : Continuous f) (hop : IsOpenMap f) (hclosed : IsClosedMap f)
    (hsurj : Function.Surjective f) (x : Y → X) (hx : ∀ y, f (x y) = y)
    (U : Y → ℕ → Set X) (ho : ∀ y n, IsOpen (U y n))
    (hi : ∀ y n, x y ∈ U y n)
    (hs : ∀ y z, f z = y → (∀ n, z ∈ U y n) → z = x y) :
    Nonempty (CountableWeakBase Y) := by
  classical
  have hq : ∀ V : Set Y, IsOpen V ↔ IsOpen (f ⁻¹' V) := by
    intro V
    constructor
    · exact fun h => h.preimage hf
    · intro h
      have eq : f '' (f ⁻¹' V) = V := by
        ext y
        constructor
        · rintro ⟨a,ha,rfl⟩
          exact ha
        · intro hy
          obtain ⟨a,ha⟩ := hsurj y
          refine ⟨a,?_,ha⟩
          change f a ∈ V
          rwa [ha]
      rw [← eq]
      exact hop _ h
  refine ⟨finiteLiftWeakBase B f hf hq (fun y => {x y}) ?_ ?_⟩
  · intro y z hz
    have he : z = x y := Finset.mem_singleton.mp hz
    exact he ▸ hx y
  · intro y g hg
    have hg' : Tendsto g atTop (𝓝 (f (x y))) := by rwa [hx]
    obtain ⟨l,hl,hm⟩ := relative_Gdelta_lift B f hf hop hclosed (x y)
      (U y) (ho y) (hi y) (fun z he hz => hs y z (he.trans (hx y)) hz) g hg'
    exact ⟨x y,Finset.mem_singleton.mpr rfl,l,hl,hm⟩

/-- Countable fibers are a noncompact special case of the relative mark
theorem; no finite-boundary or isolated-fiber hypothesis. -/
theorem countable_fiber_weak_base [RegularSpace X]
    (B : CountableWeakBase X) (f : X → Y)
    (hf : Continuous f) (hop : IsOpenMap f) (hclosed : IsClosedMap f)
    (hsurj : Function.Surjective f)
    (hcount : ∀ y, {z : X | f z = y}.Countable) :
    Nonempty (CountableWeakBase Y) := by
  classical
  have hex : ∀ y : Y, ∃ z, f z = y := hsurj
  choose x hx using hex
  have he : ∀ y, ∃ g : ℕ → X, {z : X | f z = y} = range g :=
    fun y => (hcount y).exists_eq_range ⟨x y,hx y⟩
  choose g hg using he
  let U (y : Y) (n : ℕ) : Set X :=
    if g y n = x y then univ else ({g y n} : Set X)ᶜ
  refine relative_Gdelta_weak_base B f hf hop hclosed hsurj x hx U ?_ ?_ ?_
  · intro y n
    by_cases h : g y n = x y <;> simp [U,h,isOpen_compl_singleton]
  · intro y n
    by_cases h : g y n = x y
    · simp [U,h]
    · have hh : x y ≠ g y n := fun he => h he.symm
      simp [U,h,hh]
  · intro y z hz hU
    by_contra hn
    have hzR : z ∈ range (g y) := by
      rw [← hg y]
      exact hz
    obtain ⟨n,hn'⟩ := hzR
    have hne : g y n ≠ x y := fun he => hn (hn'.symm.trans he)
    have hh := hU n
    simp only [U,if_neg hne,mem_compl_iff,mem_singleton_iff] at hh
    exact hh hn'.symm

#print axioms closed_relative_lift
#print axioms relative_Gdelta_lift
#print axioms relative_Gdelta_weak_base
#print axioms countable_fiber_weak_base
end ClosedRelativeLift
