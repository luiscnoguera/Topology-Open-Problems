import Mathlib

/-! Endpoint tests for bounded concatenations of local P1144 approximants.
The relation on a compact spacetime block includes time in both endpoints.
A one-step limit comes from local graph convergence. Transitivity at the
limit comes from gluing. The approximating relations need neither property. -/

open Filter Set
open scoped Topology
namespace BoundedSwitching

variable {X : Type*} [MetricSpace X]

def LimitsInto (W : ℕ → X → X → Prop) (R : X → X → Prop) : Prop :=
  ∀ (i : ℕ → ℕ), StrictMono i → ∀ (a b : ℕ → X) (x y : X),
    Tendsto a atTop (𝓝 x) → Tendsto b atTop (𝓝 y) →
    (∀ n, W (i n) (a n) (b n)) → R x y

def Steps (W : X → X → Prop) : ℕ → X → X → Prop
  | 0, x, y => x = y
  | k+1, x, y => ∃ z, Steps W k x z ∧ W z y

theorem finite_union {J : Type*} [Finite J] (W : J → ℕ → X → X → Prop)
    (R : X → X → Prop) (h : ∀ j, LimitsInto (W j) R) :
    LimitsInto (fun n x y => ∃ j, W j n x y) R := by
  classical
  intro i hi a b x y ha hb hw
  choose label hl using hw
  obtain ⟨j,hj⟩ : ∃ j, ∃ᶠ n in atTop, label n = j := by
    by_contra hn
    have he : ∀ᶠ n in atTop, ∀ j, label n ≠ j :=
      eventually_all.mpr (fun j => not_frequently.mp (fun hj => hn ⟨j,hj⟩))
    obtain ⟨n,hm⟩ := he.exists
    exact hm (label n) rfl
  obtain ⟨u,hu,he⟩ := extraction_of_frequently_atTop hj
  refine h j (i ∘ u) (hi.comp hu) (a ∘ u) (b ∘ u) x y
    (ha.comp hu.tendsto_atTop) (hb.comp hu.tendsto_atTop) ?_
  intro n
  have ht := hl (u n)
  rw [he n] at ht
  exact ht

variable [CompactSpace X]

theorem compose_limits (U V : ℕ → X → X → Prop) (R : X → X → Prop)
    (ht : Transitive R) (hu : LimitsInto U R) (hv : LimitsInto V R) :
    LimitsInto (fun n x y => ∃ z, U n x z ∧ V n z y) R := by
  intro i hi a b x y ha hb hw
  choose z hz hz' using hw
  obtain ⟨w,_,j,hj,hlim⟩ := isCompact_univ.isSeqCompact
    (x := z) (fun _ => Set.mem_univ _)
  exact ht (hu (i ∘ j) (hi.comp hj) (a ∘ j) (z ∘ j) x w
    (ha.comp hj.tendsto_atTop) hlim (fun n => hz (j n)))
    (hv (i ∘ j) (hi.comp hj) (z ∘ j) (b ∘ j) w y
      hlim (hb.comp hj.tendsto_atTop) (fun n => hz' (j n)))

theorem bounded_steps (W : ℕ → X → X → Prop) (R : X → X → Prop)
    (hr : Reflexive R) (ht : Transitive R) (hw : LimitsInto W R) (k : ℕ) :
    LimitsInto (fun n => Steps (W n) k) R := by
  induction k with
  | zero =>
    intro i _ a b x y ha hb he
    have hab : a=b := funext (fun n => he n)
    subst b
    have hxy := tendsto_nhds_unique ha hb
    subst y
    exact hr x
  | succ k ih =>
    exact compose_limits (fun n => Steps (W n) k) W R ht ih hw

theorem exclude_closed (W : ℕ → X → X → Prop) (R : X → X → Prop)
    (hw : LimitsInto W R) (F : Set (X × X)) (hF : IsClosed F)
    (hbad : ∀ x y, (x,y) ∈ F → ¬ R x y) :
    ∀ᶠ n in atTop, ∀ x y, W n x y → (x,y) ∉ F := by
  classical
  by_contra h
  have hf : ∃ᶠ n in atTop, ¬ (∀ x y, W n x y → (x,y) ∉ F) := by
    change ¬ (∀ᶠ n in atTop, ¬ ¬ (∀ x y, W n x y → (x,y) ∉ F))
    simpa only [not_not] using h
  obtain ⟨i,hi,hn⟩ := extraction_of_frequently_atTop hf
  push_neg at hn
  choose a b hw' hf' using hn
  obtain ⟨z,hz,j,hj,hlim⟩ := hF.isCompact.isSeqCompact
    (x := fun n => (a n,b n)) hf'
  exact hbad z.1 z.2 hz (hw (i ∘ j) (hi.comp hj) (a ∘ j) (b ∘ j)
    z.1 z.2 (continuous_fst.continuousAt.tendsto.comp hlim)
    (continuous_snd.continuousAt.tendsto.comp hlim) (fun n => hw' (j n)))

theorem finite_atlas_exclusion {J : Type*} [Finite J]
    (W : J → ℕ → X → X → Prop) (R : X → X → Prop)
    (hr : Reflexive R) (ht : Transitive R) (hw : ∀ j, LimitsInto (W j) R)
    (k : ℕ) (F : Set (X × X)) (hF : IsClosed F)
    (hbad : ∀ x y, (x,y) ∈ F → ¬ R x y) :
    ∀ᶠ n in atTop, ∀ x y, Steps (fun a b => ∃ j, W j n a b) k x y → (x,y) ∉ F :=
  exclude_closed _ R (bounded_steps _ R hr ht (finite_union W R hw) k) F hF hbad

#print axioms finite_union
#print axioms compose_limits
#print axioms bounded_steps
#print axioms exclude_closed
#print axioms finite_atlas_exclusion
end BoundedSwitching
