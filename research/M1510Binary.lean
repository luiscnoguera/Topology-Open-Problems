import Mathlib

open Set

namespace M1510

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z]

def bit (b : Bool) : ℝ := if b then 1 else 0

omit [TopologicalSpace Y] in
/-- Finite bit realization in compact fibres gives simultaneous realization
of every infinite binary pattern. -/
theorem all_bits (f : X → Y) (u : ℕ → X → ℝ)
    (hu : ∀ n, Continuous (u n))
    (hf : ∀ y, IsCompact (f ⁻¹' {y}))
    (hclosed : ∀ y, IsClosed (f ⁻¹' {y}))
    (hfinite : ∀ (y : Y) (b : ℕ → Bool) (n : ℕ), ∃ x,
      f x = y ∧ ∀ k < n, u k x = bit (b k)) :
    ∀ (y : Y) (b : ℕ → Bool), ∃ x, f x = y ∧ ∀ k, u k x = bit (b k) := by
  intro y b
  let A : ℕ → Set X := fun n => {x | f x = y ∧ ∀ k < n, u k x = bit (b k)}
  have hnest : ∀ n, A (n+1) ⊆ A n := by
    intro n x hx
    exact ⟨hx.1, fun k hk => hx.2 k (by omega)⟩
  have hne : ∀ n, (A n).Nonempty := fun n => hfinite y b n
  have h0 : A 0 = f ⁻¹' {y} := by
    ext x
    simp [A]
  have hcl : ∀ n, IsClosed (A n) := by
    intro n
    have heq : A n = (f ⁻¹' {y}) ∩ ⋂ k : {k : ℕ // k < n},
        (u k.val ⁻¹' {bit (b k.val)}) := by
      ext x
      simp only [A, mem_setOf_eq, mem_inter_iff, mem_preimage,
        mem_singleton_iff, mem_iInter, Subtype.forall]
    rw [heq]
    exact (hclosed y).inter (isClosed_iInter (fun k => isClosed_singleton.preimage (hu k.val)))
  have h0c : IsCompact (A 0) := h0.symm ▸ hf y
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed A
    hnest hne h0c hcl
  have hmem : ∀ n, x ∈ A n := mem_iInter.mp hx
  exact ⟨x, (hmem 0).1, fun k => (hmem (k+1)).2 k (Nat.lt_succ_self k)⟩

/-- A continuous decoding of the binary cube yields the two exact
book conclusions, simultaneously, from the finite-pattern witness. -/
theorem interval_factor (f : X → Y) (u : ℕ → X → ℝ)
    (q : (ℕ → ℝ) → Z) (hq : Continuous q)
    (hdecode : ∀ z : Z, ∃ b : ℕ → Bool, q (fun n => bit (b n)) = z)
    (hfcont : Continuous f) (hu : ∀ n, Continuous (u n))
    (hf : ∀ y, IsCompact (f ⁻¹' {y}))
    (hclosed : ∀ y, IsClosed (f ⁻¹' {y}))
    (hfinite : ∀ (y : Y) (b : ℕ → Bool) (n : ℕ), ∃ x,
      f x = y ∧ ∀ k < n, u k x = bit (b k)) :
    ∃ h : X → Z, Continuous h ∧
      (∀ y z, ∃ x, f x = y ∧ h x = z) ∧
      Continuous (fun x => (f x, h x)) ∧
      Function.Surjective (fun x => (f x, h x)) := by
  let h : X → Z := fun x => q (fun n => u n x)
  have hc : Continuous h := hq.comp (continuous_pi hu)
  have hs : ∀ y z, ∃ x, f x = y ∧ h x = z := by
    intro y z
    obtain ⟨b,hb⟩ := hdecode z
    obtain ⟨x,hx,hbits⟩ := all_bits f u hu hf hclosed hfinite y b
    refine ⟨x,hx,?_⟩
    change q (fun n => u n x) = z
    rw [funext hbits]
    exact hb
  refine ⟨h,hc,hs,hfcont.prodMk hc,?_⟩
  intro p
  obtain ⟨x,hx,hy⟩ := hs p.1 p.2
  exact ⟨x,Prod.ext hx hy⟩

end M1510
#print axioms M1510.all_bits
#print axioms M1510.interval_factor
