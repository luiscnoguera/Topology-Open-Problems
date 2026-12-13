import P80CoverSelection

namespace P81CoverColor
open P80CoverSelection

variable {F α : Type*} [CompleteLattice α]

def Seeds {n : ℕ} (B : Set F) (obs : Fin n → F → α) (color : B → Fin n)
    (i : Fin n) : Set α :=
  {u | ∃ g : B, color g = i ∧ obs i g.1 = u}

/-- One exclusion packet must reject each label somewhere in the same packet. -/
def CoverPacket {n : ℕ} (B : Set F) (obs : Fin n → F → α)
    (center : F) : Prop :=
  ∃ bad : Fin n → Set α,
    (∀ i, DirectedClosed (bad i) ∧ obs i center ∉ bad i) ∧
    ∀ g : B, ∃ i, obs i g.1 ∈ bad i

def ColorBarrier {n : ℕ} (B : Set F) (obs : Fin n → F → α)
    (center : F) : Prop :=
  ∃ color : B → Fin n, ∀ i, ¬ CoverTree (Seeds B obs color i) (obs i center)

/-- Exact finite coloring transfer; does not equate the Scott topology of a
product with the product of Scott topologies. -/
theorem packet_iff_color {n : ℕ} (B : Set F) (obs : Fin n → F → α) (center : F) :
    CoverPacket B obs center ↔ ColorBarrier B obs center := by
  classical
  constructor
  · rintro ⟨bad, hbad, hf⟩
    choose color hcolor using hf
    refine ⟨color, fun i htree => (hbad i).2 ?_⟩
    apply coverTree_sound ((coverClosed_iff_directedClosed _).2 (hbad i).1) _ htree
    rintro _ ⟨g, hgi, rfl⟩
    simpa only [hgi] using hcolor g
  · rintro ⟨color, hc⟩
    refine ⟨fun i => {u | CoverTree (Seeds B obs color i) u}, ?_, ?_⟩
    · intro i
      exact ⟨(coverClosed_iff_directedClosed _).1 (coverTree_closed _), hc i⟩
    · intro g
      exact ⟨color g, CoverTree.seed ⟨g, rfl, rfl⟩⟩

/-- Replacing the packet property by the cover-color property preserves
the characterization by existence of a regular locally compact source,
provided by the rectangle theorem. The source type may encode topology,
the map and its side conditions. -/
theorem presentation_transport {P : Type*} {Goal : Prop}
    (Stable : P → Set F → Prop)
    (book : Goal ↔ ∃ p : P, ∀ B : Set F, Stable p B → ∀ f ∉ B,
      ∃ n : ℕ, ∃ obs : Fin n → F → α, CoverPacket B obs f) :
    Goal ↔ ∃ p : P, ∀ B : Set F, Stable p B → ∀ f ∉ B,
      ∃ n : ℕ, ∃ obs : Fin n → F → α, ColorBarrier B obs f := by
  rw [book]
  simp only [packet_iff_color]

end P81CoverColor

#print axioms P81CoverColor.packet_iff_color
#print axioms P81CoverColor.presentation_transport
