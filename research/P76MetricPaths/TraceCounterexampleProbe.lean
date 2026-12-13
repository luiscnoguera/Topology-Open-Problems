-- Pinned independent detector input. These goals are the compact lift,
-- finite trace, and countable-exception operations in the counterexample.
open Set

theorem sectionCompactLift {B Y : Type*} [TopologicalSpace B] [TopologicalSpace Y]
    (s : B → Y) (L : Set B) (hs : Continuous s) (hL : IsCompact L) :
    IsCompact (s '' L) := by
  show_term bridge_discover

#print axioms sectionCompactLift

theorem finiteDoubleTrace {B Y : Type*} (s t : B → Y) (L : Set B)
    (hL : L.Finite) : (s '' L ∪ t '' L).Finite := by
  show_term bridge_discover

#print axioms finiteDoubleTrace

theorem countableOmission {B : Type*} (C D : Set B)
    (hC : C.Countable) (hD : D.Countable) : (C ∪ D).Countable := by
  show_term bridge_discover

#print axioms countableOmission
