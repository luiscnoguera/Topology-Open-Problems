import Mathlib

namespace P42StrictThree
open Set Filter Topology
universe u v w
variable {D : Type u} {A : Type v} {T : Type w}

inductive Label (D A : Type*) where
  | column : D → Label D A
  | arm : ℕ → A → Label D A

def contact (support : ℕ → A → Set D) : Label D A → Label D A → Prop
  | .column d, .column e => d = e
  | .column d, .arm n a => d ∈ support n a
  | .arm n a, .column d => d ∈ support n a
  | .arm n a, .arm m b =>
      n = m ∧ (a = b ∨ (support n a ∩ support m b).Nonempty)

def twoSteps (support : ℕ → A → Set D) (l r : Label D A) : Prop :=
  ∃ mid, contact support l mid ∧ contact support mid r

theorem column_two_steps_stay_in_block
    {support : ℕ → A → Set D} {tag : ℕ → D → T} {block : ℕ → A → T}
    (hs : ∀ n a d, d ∈ support n a → tag n d = block n a)
    {d : D} {n : ℕ} {a : A}
    (h : twoSteps support (.column d) (.arm n a)) : tag n d = block n a := by
  obtain ⟨mid,h₁,h₂⟩ := h
  cases mid with
  | column e =>
    change d = e at h₁
    subst e
    exact hs n a d h₂
  | arm m b =>
    change d ∈ support m b at h₁
    change m = n ∧ (b = a ∨ (support m b ∩ support n a).Nonempty) at h₂
    obtain ⟨hmn, he⟩ := h₂
    subst m
    rcases he with hba | ⟨x,hxb,hxa⟩
    · subst b
      exact hs n a d h₁
    · exact (hs n b d h₁).trans ((hs n b x hxb).symm.trans (hs n a x hxa))

theorem across_rows_two_steps_need_shared_ground
    {support : ℕ → A → Set D} {n k : ℕ} {a b : A} (hnk : n ≠ k)
    (h : twoSteps support (.arm k b) (.arm n a)) :
    (support k b ∩ support n a).Nonempty := by
  obtain ⟨mid,h₁,h₂⟩ := h
  cases mid with
  | column d => exact ⟨d,h₁,h₂⟩
  | arm j c =>
    change k = j ∧ _ at h₁
    change j = n ∧ _ at h₂
    exact (hnk (h₁.1.trans h₂.1).symm).elim

theorem no_two_steps_for_avoided_block
    {support : ℕ → A → Set D} {tag : ℕ → D → T} {block : ℕ → A → T}
    (hs : ∀ n a d, d ∈ support n a → tag n d = block n a)
    {n : ℕ} {a : A} {l : Label D A}
    (h : match l with
      | .column d => tag n d ≠ block n a
      | .arm k b => n ≠ k ∧ Disjoint (support k b) (support n a)) :
    ¬ twoSteps support l (.arm n a) := by
  intro hreach
  cases l with
  | column d => exact h (column_two_steps_stay_in_block hs hreach)
  | arm k b =>
    obtain ⟨hnk,hd⟩ := h
    obtain ⟨d,hdb,hda⟩ := across_rows_two_steps_need_shared_ground hnk hreach
    exact Set.disjoint_left.mp hd hdb hda

section Baire
variable {I : Type*} [TopologicalSpace D] [BaireSpace D] [Nonempty D] [Countable I]

def Locked (Hit : I → D → ℕ → Prop) (J : Finset I) (N : ℕ) : Set D :=
  {d | ∀ n ≥ N, ∀ i, Hit i d n → i ∈ J}

/-- Exact two-rule Baire term recovered by the detector. -/
theorem some_lock_class_has_interior {S : I → Set D}
    (hcov : ⋃ i, closure (S i) = univ) :
    ∃ i, (interior (closure (S i))).Nonempty :=
  nonempty_interior_of_iUnion_of_closed (fun _ => isClosed_closure) hcov

/-- There need be no descriptive regularity of the sets of locked columns:
we only use their closures. -/
theorem baire_vertical_lock (Hit : I → D → ℕ → Prop)
    (hLock : ∀ d, ∃ J : Finset I, ∃ N : ℕ, d ∈ Locked Hit J N) :
    ∃ (J : Finset I) (N : ℕ), (interior (closure (Locked Hit J N))).Nonempty := by
  let F : Finset I × ℕ → Set D := fun j => closure (Locked Hit j.1 j.2)
  have hcov : ⋃ j, F j = univ := by
    apply eq_univ_of_forall
    intro d
    obtain ⟨J,N,hd⟩ := hLock d
    exact mem_iUnion.mpr ⟨(J,N),subset_closure hd⟩
  obtain ⟨⟨J,N⟩,h⟩ := some_lock_class_has_interior
    (S := fun j : Finset I × ℕ => Locked Hit j.1 j.2) hcov
  exact ⟨J,N,h⟩

end Baire

variable {I : Type*}

/-- The final incidence contradiction: a piece covering the arm meets the
locked columns high in the same row, but all those pieces miss the arm. -/
theorem locked_arm_contradiction
    {Hit : I → D → ℕ → Prop} {J : Finset I} {N n : ℕ} (hn : N ≤ n)
    {CoverArm : I → Prop}
    (hcover : ∃ i, CoverArm i)
    (hpass : ∀ i, CoverArm i → ∃ d ∈ Locked Hit J N, Hit i d n)
    (havoid : ∀ i ∈ J, ¬ CoverArm i) : False := by
  obtain ⟨i,hi⟩ := hcover
  obtain ⟨d,hd,hh⟩ := hpass i hi
  exact havoid i (hd n hn i hh) hi

#print axioms column_two_steps_stay_in_block
#print axioms across_rows_two_steps_need_shared_ground
#print axioms no_two_steps_for_avoided_block
#print axioms some_lock_class_has_interior
#print axioms baire_vertical_lock
#print axioms locked_arm_contradiction
end P42StrictThree
