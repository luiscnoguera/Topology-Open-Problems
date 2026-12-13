-- Protected equal-label pairs form a compact relation; this is the
-- first compactness bridge after the elementary-model anchoring argument.
open Set

theorem compactEqualLabelRelation {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] (q : X → Y) (hq : Continuous q)
    (A B : Set X) (hA : IsCompact A) (hB : IsCompact B) :
    IsCompact ((A ×ˢ B) ∩ {p : X × X | q p.1 = q p.2}) := by
  show_term bridge_discover

#print axioms compactEqualLabelRelation

theorem closedEqualLabels {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] (q : X → Y) (hq : Continuous q) :
    IsClosed {p : X × X | q p.1 = q p.2} := by
  show_term bridge_discover

#print axioms closedEqualLabels

theorem compactRelationCut {X : Type*} [TopologicalSpace X]
    (A B : Set X) (hA : IsCompact A) (hB : IsClosed B) :
    IsCompact (A ∩ B) := by
  show_term bridge_discover

#print axioms compactRelationCut
