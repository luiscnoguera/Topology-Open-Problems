open Set

theorem successorCut {X : Type*} [TopologicalSpace X] [T1Space X]
    (A D U : Set X) (x p : X)
    (hprev : Disjoint (closure A) D) (hD : IsClosed D)
    (hU : IsOpen U) (hx : x ∈ U) (hp : p ∈ D) (hpu : p ∉ U) :
    Disjoint (closure (insert x A)) (D \ U) := by
  show_term bridge_frontier []

theorem limitCut {X : Type*} [TopologicalSpace X]
    (A D : ℕ → Set X) (T U : Set X)
    (hcut : ∀ n, Disjoint (closure (A n)) (D n))
    (hD : IsClosed (⋂ n, D n)) (hT : T ⊆ ⋂ n, D n)
    (hpoints : (⋃ n, A n) ⊆ U)
    (hd : Disjoint U (⋂ n, D n)) :
    Disjoint (closure (⋃ n, A n)) (closure T) := by
  show_term bridge_frontier [Disjoint.mono, closure_minimal]

#print axioms successorCut
#print axioms limitCut

