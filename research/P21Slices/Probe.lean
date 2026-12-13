open Set
theorem readSlice {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]
    (p : S → X) (hp : IsOpenMap p) (W : Set S) (hw : IsOpen W) :
    IsOpen (p '' W) := by show_term bridge_discover
theorem onSlice {S I : Type*} [TopologicalSpace S] (s : Set S) (hs : s.Countable)
    (V : S → Set I) (hv : ∀ x ∈ s, (V x).Countable) :
    (⋃ x ∈ s, V x).Countable := by show_term bridge_discover
