-- Run only in the independent detector checkout pinned to 16f177aeb6c95e46960547de080a3ec3c0bcb098.
-- Unexecuted probes for the actual label-first obligations.
open Set

theorem label_trace_cut_probe {X B : Type*} [TopologicalSpace X]
    (q : X → B) (L : Set B) (E W : Set X)
    (h : IsCompact (closure E ∩ q ⁻¹' L)) (hw : W ⊆ E) :
    IsCompact ((closure E ∩ q ⁻¹' L) ∩ closure W) := by
  show_term bridge_discover

theorem label_closed_escape_probe {X B : Type*} [TopologicalSpace X]
    [TopologicalSpace B] (q : X → B) (hc : IsClosedMap q)
    (W G : Set X) (hg : IsOpen G) :
    IsClosed (q '' (closure W \ G)) := by
  show_term bridge_discover

theorem label_no_escape_probe {X B : Type*} [TopologicalSpace X]
    [TopologicalSpace B] (q : X → B) (hc : IsClosedMap q)
    (L : Set B) (W G : Set X) (hg : IsOpen G)
    (h : closure W ∩ q ⁻¹' L ⊆ G) :
    Disjoint L (closure (q '' (W \ G))) := by
  show_term bridge_discover

#print axioms label_trace_cut_probe
#print axioms label_closed_escape_probe
#print axioms label_no_escape_probe
