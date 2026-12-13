open Set
theorem readFiber {X K : Type*} [TopologicalSpace X] [TopologicalSpace K]
    (π : X → K) (hp : Continuous π) (V : Set K) (hv : IsOpen V) :
    IsOpen (π ⁻¹' V) := by show_term bridge_discover
theorem finiteImage {X K : Type*} (π : X → K) (A : Set X) (h : A.Finite) :
    (π '' A).Finite := by show_term bridge_discover
