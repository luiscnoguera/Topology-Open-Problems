import Mathlib.Topology.Clopen
import Mathlib.Topology.MetricSpace.Perfect
import Mathlib.Data.Real.Cardinality

open Set Function

namespace BridgeReuse

variable {X : Type*} [TopologicalSpace X]

def Cleaves (A : Set X) {Z : Type*} (f : X → Z) : Prop :=
  ∀ x ∈ A, ∀ y ∉ A, f x ≠ f y

def StripClopen (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ f : X → ℝ, Continuous f → ∀ a b : ℚ, a < b →
    ∃ U : Set X, IsClopen U ∧ {x | f x ≤ (a : ℝ)} ⊆ U ∧ U ⊆ {x | f x < (b : ℝ)}

theorem real_cleaver_of_countable_code (hX : StripClopen X)
    {A : Set X} {g : X → ℕ → ℝ} (hg : Continuous g) (hA : Cleaves A g) :
    ∃ f : X → ℝ, Continuous f ∧ Cleaves A f := by
  classical
  let T := ℕ × ℚ × ℚ
  have strips (t : T) : ∃ U : Set X, IsClopen U ∧
      (t.2.1 < t.2.2 → {x | g x t.1 ≤ (t.2.1 : ℝ)} ⊆ U ∧
        U ⊆ {x | g x t.1 < (t.2.2 : ℝ)}) := by
    by_cases ht : t.2.1 < t.2.2
    · obtain ⟨U, hU, hs⟩ := hX (fun x => g x t.1) ((continuous_apply t.1).comp hg) _ _ ht
      exact ⟨U, hU, fun _ => hs⟩
    · exact ⟨∅, isClopen_empty, fun h => (ht h).elim⟩
  choose U hU hstrip using strips
  let bits : X → (ℕ → Bool) := fun x n =>
    match Encodable.decode (α := T) n with
    | none => false
    | some t => (U t).boolIndicator x
  have hbits : Continuous bits := by
    apply continuous_pi
    intro n
    unfold bits
    cases Encodable.decode (α := T) n with
    | none => exact continuous_const
    | some t => exact (continuous_boolIndicator_iff_isClopen _).2 (hU t)
  have reflects (x y : X) (hxy : bits x = bits y) : g x = g y := by
    have deny (u v : X) (huv : bits u = bits v) (i : ℕ) :
        ¬ g u i < g v i := by
      intro hlt
      obtain ⟨b, hub, hbv⟩ := exists_rat_btwn hlt
      obtain ⟨a, hua, hab⟩ := exists_rat_btwn hub
      let t : T := (i, a, b)
      have htab : t.2.1 < t.2.2 := by exact_mod_cast hab
      have hu : u ∈ U t := (hstrip t htab).1 hua.le
      have hv : v ∉ U t := fun hv => (not_lt_of_ge hbv.le) ((hstrip t htab).2 hv)
      have hsame := congrFun huv (Encodable.encode t)
      have hu' : (U t).boolIndicator u = true := ((U t).mem_iff_boolIndicator u).1 hu
      have hv' : (U t).boolIndicator v = false := ((U t).not_mem_iff_boolIndicator v).1 hv
      simp [bits, hu', hv'] at hsame
    funext i
    exact le_antisymm (le_of_not_gt (deny y x hxy.symm i)) (le_of_not_gt (deny x y hxy i))
  obtain ⟨e, -, he, hinj⟩ := (isClosed_univ : IsClosed (univ : Set ℝ))
    |>.exists_nat_bool_injection_of_not_countable Cardinal.not_countable_real
  exact ⟨e ∘ bits, he.comp hbits, fun x hx y hy h => hA x hx y hy (reflects x y (hinj h))⟩

theorem real_cleavability_iff_countable_code (hX : StripClopen X) :
    (∀ A : Set X, ∃ f : X → ℝ, Continuous f ∧ Cleaves A f) ↔
    (∀ A : Set X, ∃ g : X → (ℕ → ℝ), Continuous g ∧ Cleaves A g) := by
  constructor
  · intro h A
    obtain ⟨f, hf, hA⟩ := h A
    exact ⟨fun x _ => f x, continuous_pi (fun _ => hf),
      fun x hx y hy hc => hA x hx y hy (congrFun hc 0)⟩
  · intro h A
    obtain ⟨g, hg, hA⟩ := h A
    exact real_cleaver_of_countable_code hX hg hA

end BridgeReuse

#print axioms BridgeReuse.real_cleavability_iff_countable_code
