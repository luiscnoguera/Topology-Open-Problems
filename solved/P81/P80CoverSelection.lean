import Mathlib.Order.CompleteLattice.Finset

namespace P80CoverSelection

variable {α : Type*} [CompleteLattice α]

/-- The algebraic version of the covering tree. Downward steps can be
    absorbed into the cover by intersection in the open-set model. -/
inductive CoverTree (seeds : Set α) : α → Prop
  | seed {u : α} (hu : u ∈ seeds) : CoverTree seeds u
  | lower {u v : α} (h : u ≤ v) (hv : CoverTree seeds v) : CoverTree seeds u
  | cover (s : Set α)
      (h : ∀ t : Finset α, (↑t : Set α) ⊆ s → CoverTree seeds (sSup (↑t : Set α))) :
      CoverTree seeds (sSup s)

/-- Closure under the finite-subfamily presentation of Scott covers.
    We require the empty finite subfamily as well. -/
def CoverClosed (F : Set α) : Prop :=
  (∀ ⦃u v⦄, u ≤ v → v ∈ F → u ∈ F) ∧
  (∀ s : Set α, (∀ t : Finset α, (↑t : Set α) ⊆ s → sSup (↑t : Set α) ∈ F) → sSup s ∈ F)

/-- Downward closure and closure under nonempty directed suprema. -/
def DirectedClosed (F : Set α) : Prop :=
  (∀ ⦃u v⦄, u ≤ v → v ∈ F → u ∈ F) ∧
  (∀ s : Set α, s.Nonempty →
    (∀ a ∈ s, ∀ b ∈ s, ∃ c ∈ s, a ≤ c ∧ b ≤ c) →
    s ⊆ F → sSup s ∈ F)

theorem coverClosed_iff_directedClosed (F : Set α) :
    CoverClosed F ↔ DirectedClosed F := by
  classical
  constructor
  · rintro ⟨hl, hc⟩
    refine ⟨hl, ?_⟩
    intro s hs hd hsub
    apply hc
    intro t ht
    have aux : ∀ u : Finset α, (↑u : Set α) ⊆ s →
        ∃ b ∈ s, ∀ a ∈ u, a ≤ b := by
      intro u
      induction u using Finset.induction_on with
      | empty =>
        intro _
        obtain ⟨b, hb⟩ := hs
        exact ⟨b, hb, by simp⟩
      | @insert a u ha ih =>
        intro hu
        obtain ⟨b, hb, hbnd⟩ := ih (fun x hx => hu (Finset.mem_insert_of_mem hx))
        have ha' : a ∈ s := hu (Finset.mem_insert_self a u)
        obtain ⟨c, hc, hac, hbc⟩ := hd a ha' b hb
        refine ⟨c, hc, ?_⟩
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hac
        · exact (hbnd x hx).trans hbc
    obtain ⟨b, hb, hbnd⟩ := aux t ht
    exact hl (sSup_le hbnd) (hsub hb)
  · rintro ⟨hl, hd⟩
    refine ⟨hl, ?_⟩
    intro s h
    let d : Set α := {u | ∃ t : Finset α, (↑t : Set α) ⊆ s ∧ u = sSup (↑t : Set α)}
    have heq : sSup d = sSup s := by
      apply le_antisymm
      · apply sSup_le
        rintro _ ⟨t, ht, rfl⟩
        exact sSup_le (fun _ hx => le_sSup (ht hx))
      · apply sSup_le
        intro a ha
        have ha' : sSup (↑({a} : Finset α) : Set α) ∈ d := by
          refine ⟨{a}, ?_, rfl⟩
          intro x hx
          have : x = a := Finset.mem_singleton.mp hx
          simpa [this] using ha
        exact (le_sSup (show a ∈ (↑({a} : Finset α) : Set α) from
          Finset.mem_singleton_self a)).trans (le_sSup ha')
    rw [← heq]
    apply hd
    · exact ⟨_, ⟨∅, by simp, rfl⟩⟩
    · rintro _ ⟨t, ht, rfl⟩ _ ⟨u, hu, rfl⟩
      refine ⟨sSup (↑(t ∪ u) : Set α), ⟨t ∪ u, ?_, rfl⟩, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_union.mp hx with hx | hx
        · exact ht hx
        · exact hu hx
      · exact sSup_le (fun _ hx => le_sSup (Finset.mem_union.mpr (Or.inl hx)))
      · exact sSup_le (fun _ hx => le_sSup (Finset.mem_union.mpr (Or.inr hx)))
    · rintro _ ⟨t, ht, rfl⟩
      exact h t ht

theorem coverTree_sound {seeds F : Set α} (hF : CoverClosed F) (hseed : seeds ⊆ F)
    {u : α} (hu : CoverTree seeds u) : u ∈ F := by
  induction hu with
  | seed h => exact hseed h
  | lower h _ ih => exact hF.1 h ih
  | cover s _ ih => exact hF.2 s ih

theorem coverTree_closed (seeds : Set α) :
    CoverClosed {u | CoverTree seeds u} := by
  exact ⟨fun _ _ h hv => CoverTree.lower h hv, fun s ht => CoverTree.cover s ht⟩

/-- Any assignment of seed neighborhoods hitting every observation forces
    the top into the covering closure iff a top test has a single
    observation that forces all its proposed witnesses outside the bad set. -/
theorem assignment_iff_test {ι : Type*} (witness : ι → α → Prop) :
    (∀ a : ι → α, (∀ i, witness i (a i)) → CoverTree (Set.range a) ⊤) ↔
    (∀ F : Set α, CoverClosed F → ⊤ ∉ F → ∃ i, ∀ v, witness i v → v ∉ F) := by
  classical
  constructor
  · intro h F hF hn
    by_contra! hall
    choose a ha hmem using hall
    apply hn
    exact coverTree_sound hF (by rintro _ ⟨i, rfl⟩; exact hmem i) (h a ha)
  · intro h a ha
    by_contra hn
    obtain ⟨i, hi⟩ := h {u | CoverTree (Set.range a) u} (coverTree_closed _) hn
    exact hi (a i) (ha i) (.seed ⟨i, rfl⟩)

/-- Version using directed closure, for instantiation in the lattice of opens. -/
theorem assignment_iff_directed_test {ι : Type*} (witness : ι → α → Prop) :
    (∀ a : ι → α, (∀ i, witness i (a i)) → CoverTree (Set.range a) ⊤) ↔
    (∀ F : Set α, DirectedClosed F → ⊤ ∉ F → ∃ i, ∀ v, witness i v → v ∉ F) := by
  rw [assignment_iff_test]
  simp only [coverClosed_iff_directedClosed]

end P80CoverSelection

#print axioms P80CoverSelection.coverTree_sound
#print axioms P80CoverSelection.coverTree_closed
#print axioms P80CoverSelection.assignment_iff_test

#print axioms P80CoverSelection.coverClosed_iff_directedClosed

#print axioms P80CoverSelection.assignment_iff_directed_test
