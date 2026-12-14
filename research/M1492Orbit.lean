import Mathlib

/-! m1492, Chapter 63 Q4.2: finite-coordinate orbit reconstruction.
This file audits the closed orbit-code realization direction; the scalar
observation necessity and finite-incidence characterization are separate. -/

namespace M1492Orbit

abbrev Code := ℕ → ℕ → Set.Icc (0 : ℝ) 1

def shift (z : Code) : Code := fun t n => z (t + 1) n

theorem continuous_shift : Continuous shift := by
  unfold shift
  exact continuous_pi (fun t => continuous_pi (fun n =>
    (continuous_apply n).comp (continuous_apply (t + 1))))

variable {X : Type*} (T : X → X)
variable (e : X → Code)

theorem closed_code_realization (hc : IsClosed (Set.range e))
    (he : Function.Injective e)
    (hs : ∀ x, e (T x) = shift (e x)) :
    ∃ (f : X ≃ Set.range e) (g : Set.range e → Set.range e),
      CompactSpace (Set.range e) ∧ Continuous g ∧
      (∀ x, f (T x) = g (f x)) := by
  let f : X ≃ Set.range e := Equiv.ofInjective e he
  let g : Set.range e → Set.range e := fun z =>
    ⟨shift z.val, by
      obtain ⟨x, hx⟩ := z.property
      exact ⟨T x, (hs x).trans (congrArg shift hx)⟩⟩
  have hcompact : IsCompact (Set.range e) := hc.isCompact
  letI : CompactSpace (Set.range e) := isCompact_iff_compactSpace.mp hcompact
  refine ⟨f, g, inferInstance, ?_, ?_⟩
  · exact (continuous_shift.comp continuous_subtype_val).subtype_mk _
  · intro x
    apply Subtype.ext
    exact hs x

theorem continuous_of_open_fibers {Y Z : Type*}
    [TopologicalSpace Y] [TopologicalSpace Z] (f : Y → Z)
    (h : ∀ z, IsOpen (f ⁻¹' {z})) : Continuous f := by
  rw [continuous_def]
  intro U _
  have hEq : f ⁻¹' U = ⋃ z ∈ U, f ⁻¹' {z} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_singleton_iff]
    constructor
    · intro hx
      exact ⟨f x, hx, rfl⟩
    · rintro ⟨z, hz, hx⟩
      simpa only [hx] using hz
  rw [hEq]
  exact isOpen_iUnion (fun z => isOpen_iUnion (fun _ => h z))

theorem open_fibers_of_finite_range {Y Z : Type*}
    [TopologicalSpace Y] [TopologicalSpace Z] [T1Space Z] (f : Y → Z)
    (hf : Continuous f) (hfin : (Set.range f).Finite) (z : Z) :
    IsOpen (f ⁻¹' {z}) := by
  have hclosed : IsClosed (Set.range f \ {z}) :=
    (hfin.subset (Set.diff_subset)).isClosed
  have hEq : f ⁻¹' {z} = f ⁻¹' (Set.range f \ {z})ᶜ := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff,
      Set.mem_diff, Set.mem_range, not_and, not_not]
    constructor
    · intro hx _
      exact hx
    · intro hx
      exact hx ⟨x, rfl⟩
  rw [hEq]
  exact hclosed.isOpen_compl.preimage hf

end M1492Orbit

#print axioms M1492Orbit.continuous_shift
#print axioms M1492Orbit.closed_code_realization
#print axioms M1492Orbit.continuous_of_open_fibers
#print axioms M1492Orbit.open_fibers_of_finite_range
