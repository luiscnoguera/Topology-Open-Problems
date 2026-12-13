open Set
theorem missingFiber {X K : Type*} [TopologicalSpace K] [T1Space K]
    {A : Set X} (π : X → K) (ha : A.Finite) :
    IsOpen (π '' A)ᶜ := by
  show_term bridge_discover
theorem smallExclusions {X D : Type*} {C : Set X} (p : X → D) (hc : C.Countable) :
    (p '' C).Countable := by
  show_term bridge_discover
