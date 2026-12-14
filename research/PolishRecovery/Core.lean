import Mathlib
open Set Topology

def strictTail (f g : ℕ → ℕ) : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, f n < g n

theorem strictTailAsymm {f g : ℕ → ℕ}
    (h : strictTail f g) : ¬ strictTail g f := by
  rintro ⟨M, hM⟩
  obtain ⟨N, hN⟩ := h
  have h1 := hN (max M N) (le_max_right M N)
  have h2 := hM (max M N) (le_max_left M N)
  omega
#print axioms strictTailAsymm

theorem diagonalDominates (g : ℕ → ℕ → ℕ) :
    ∃ f : ℕ → ℕ, ∀ i, strictTail (g i) f := by
  refine ⟨fun n => (Finset.range (n+1)).sup (fun i => g i n) + 1, ?_⟩
  intro i
  refine ⟨i, ?_⟩
  intro n hn
  have hi : i ∈ Finset.range (n+1) := Finset.mem_range.mpr (by omega)
  have h : g i n ≤ (Finset.range (n+1)).sup (fun j => g j n) :=
    Finset.le_sup (f := fun j => g j n) hi
  exact Nat.lt_succ_of_le h
#print axioms diagonalDominates

theorem tailStageClosed (f : ℕ → ℕ) (N : ℕ) :
    IsClosed {g : ℕ → ℕ | ∀ n : ℕ, f (N+n) < g (N+n)} := by
  have he : {g : ℕ → ℕ | ∀ n : ℕ, f (N+n) < g (N+n)} =
      ⋂ n : ℕ, {g : ℕ → ℕ | f (N+n)+1 ≤ g (N+n)} := by
    ext g
    simp only [mem_setOf_eq, mem_iInter]
    exact forall_congr' (fun n => Nat.succ_le_iff.symm)
  rw [he]
  exact isClosed_iInter (fun n => isClosed_le continuous_const (continuous_apply (N+n)))
#print axioms tailStageClosed

theorem countablePolishProduct {ι : Type*} [Countable ι] (Y : ι → Type*)
    [∀ i, TopologicalSpace (Y i)] [∀ i, PolishSpace (Y i)] :
    PolishSpace (∀ i, Y i) := by infer_instance
#print axioms countablePolishProduct
