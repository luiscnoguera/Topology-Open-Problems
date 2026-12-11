import Mathlib

namespace ClosureBridge

variable {X D V E I : Type*}

theorem observable_fidelity (obs : X → D) (P : Set X)
    (A : D → ℝ → Option V) (R : ℝ → V → X → Prop) :
    (∀ x ∈ P, ∀ e v, A (obs x) e = some v → R e v x) ↔
    (∀ d e v, A d e = some v → ∀ x ∈ P, obs x = d → R e v x) := by
  constructor
  · intro h d e v hv x hx hd
    exact h x hx e v (by rw [hd]; exact hv)
  · intro h x hx e v hv
    exact h (obs x) e v hv x hx rfl

theorem smallest_report (C : Set X) (I₀ : X → E) (B : Set E) :
    (∀ x ∈ C, I₀ x ∈ B) ↔ I₀ '' C ⊆ B := by
  constructor
  · intro h y hy
    rcases hy with ⟨x, hx, rfl⟩
    exact h x hx
  · intro h x hx
    exact h ⟨x, hx, rfl⟩

theorem finite_catalog_threshold (s : Finset I) (Good : I → Prop)
    (F : I → ℝ → Prop)
    (h : ∀ i ∈ s, ∃ b : ℝ, 0 < b ∧ ∀ e : ℝ, e < b → F i e → Good i) :
    ∃ b : ℝ, 0 < b ∧ ∀ i ∈ s, ∀ e : ℝ, e < b → F i e → Good i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      refine ⟨1, by norm_num, ?_⟩
      simp
  | @insert a s ha ih =>
      obtain ⟨b, hb, hB⟩ := h a (Finset.mem_insert_self a s)
      obtain ⟨c, hc, hC⟩ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
      refine ⟨min b c, lt_min hb hc, ?_⟩
      intro i hi e he hf
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact hB e (lt_of_lt_of_le he (min_le_left b c)) hf
      · exact hC i hi e (lt_of_lt_of_le he (min_le_right b c)) hf

theorem catalog_pair (Good : I → Prop) (Exact : I → I → Prop)
    (h : ∀ i j, Good i → Good j → Exact i j)
    (s : Finset I) (F : I → ℝ → Prop) (b : ℝ)
    (hb : ∀ i ∈ s, ∀ e : ℝ, e < b → F i e → Good i)
    {i j : I} {e f : ℝ} (hi : i ∈ s) (hj : j ∈ s)
    (he : e < b) (hf : f < b) (hfi : F i e) (hfj : F j f) :
    Exact i j :=
  h i j (hb i hi e he hfi) (hb j hj f hf hfj)

#print axioms observable_fidelity
#print axioms smallest_report
#print axioms finite_catalog_threshold
#print axioms catalog_pair

end ClosureBridge
