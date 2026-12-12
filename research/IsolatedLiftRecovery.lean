import P92FiniteLiftCompression
open Set Filter Topology WeakBaseTransfer FiniteLiftCompression
universe u v
namespace IsolatedLiftRecovery
variable {X : Type u} [TopologicalSpace X] [T2Space X]
variable {Y : Type v} [TopologicalSpace Y] [T2Space Y]
omit [T2Space X] in
theorem nonclosed_sequence (B : CountableWeakBase X) (A : Set X)
    (h : ¬ IsClosed A) : ∃ z ∉ A, ∃ g : ℕ → X,
      (∀ n, g n ∈ A) ∧ Tendsto g atTop (𝓝 z) := by
  classical
  by_contra hn
  push_neg at hn
  apply h
  rw [← isOpen_compl_iff,B.open_iff]
  intro z hz
  apply countable_test_of_no_sequence B z A
  rintro ⟨g,hg,hlim⟩
  exact hn z hz g hg hlim
omit [T2Space X] in
theorem isolated_fiber_lift (B : CountableWeakBase X) (f : X → Y)
    (hf : Continuous f) (hop : IsOpenMap f) (x : X) (C : Set X)
    (hc : IsClosed C) (hx : x ∈ interior C)
    (hiso : ∀ z ∈ C, f z = f x → z = x)
    (g : ℕ → Y) (hg : Tendsto g atTop (𝓝 (f x))) :
    ∃ h : ℕ → X, Tendsto h atTop (𝓝 x) ∧ ∀ n, ∃ m, f (h n) = g m := by
  classical
  by_cases he : f x ∈ range g
  · obtain ⟨m,hm⟩ := he
    exact ⟨fun _ => x,tendsto_const_nhds,fun _ => ⟨m,hm.symm⟩⟩
  let A := C ∩ f ⁻¹' range g
  have hcl : x ∈ closure A := by
    rw [mem_closure_iff]
    intro U hU hxU
    have hopen : IsOpen (f '' (U ∩ interior C)) := hop _ (hU.inter isOpen_interior)
    have hmem : f x ∈ f '' (U ∩ interior C) := ⟨x,⟨hxU,hx⟩,rfl⟩
    obtain ⟨N,hN⟩ := eventually_atTop.mp (tendsto_nhds.mp hg _ hopen hmem)
    obtain ⟨z,hz,hfz⟩ := hN N le_rfl
    exact ⟨z,hz.1,interior_subset hz.2,N,hfz.symm⟩
  have hn : ¬ IsClosed A := fun h => he ((h.closure_eq ▸ hcl).2)
  obtain ⟨z,hz,h,hh,hlim⟩ := nonclosed_sequence B A hn
  have hzC : z ∈ C := hc.mem_of_tendsto hlim (Eventually.of_forall fun n => (hh n).1)
  have hr : IsClosed (insert (f x) (range g)) := hg.isCompact_insert_range.isClosed
  have hzy : f z ∈ insert (f x) (range g) := hr.mem_of_tendsto
    (hf.continuousAt.tendsto.comp hlim) (Eventually.of_forall fun n => Or.inr (hh n).2)
  have heq : f z = f x := by
    rcases hzy with hzy|hzy
    · exact hzy
    · exact False.elim (hz ⟨hzC,hzy⟩)
  have hzx := hiso z hzC heq
  refine ⟨h,hzx ▸ hlim,?_⟩
  intro n
  obtain ⟨m,hm⟩ := (hh n).2
  exact ⟨m,hm.symm⟩
theorem isolated_fiber_weak_base (B : CountableWeakBase X) (f : X → Y)
    (hf : Continuous f) (hop : IsOpenMap f)
    (hq : ∀ U : Set Y, IsOpen U ↔ IsOpen (f ⁻¹' U))
    (x : Y → X) (hx : ∀ y, f (x y) = y)
    (C : Y → Set X) (hc : ∀ y, IsClosed (C y))
    (hi : ∀ y, x y ∈ interior (C y))
    (hiso : ∀ y z, z ∈ C y → f z = y → z = x y) :
    Nonempty (CountableWeakBase Y) := by
  classical
  refine ⟨finiteLiftWeakBase B f hf hq (fun y => {x y}) ?_ ?_⟩
  · intro y z hz
    have he : z = x y := Finset.mem_singleton.mp hz
    exact he ▸ hx y
  · intro y g hg
    have hg' : Tendsto g atTop (𝓝 (f (x y))) := by rwa [hx]
    obtain ⟨h,hh,hm⟩ := isolated_fiber_lift B f hf hop (x y) (C y) (hc y) (hi y)
      (fun z hz he => hiso y z hz (he.trans (hx y))) g hg'
    exact ⟨x y,Finset.mem_singleton.mpr rfl,h,hh,hm⟩
#print axioms isolated_fiber_lift
#print axioms isolated_fiber_weak_base
end IsolatedLiftRecovery
