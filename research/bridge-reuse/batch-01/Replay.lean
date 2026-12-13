import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Clopen

open Set

theorem countable_closed_cover_interior {X I : Type*} [TopologicalSpace X]
    [BaireSpace X] [Nonempty X] [Countable I] (F : I → Set X)
    (hc : ∀ i, IsClosed (F i)) (hU : ⋃ i, F i = univ) :
    ∃ i, (interior (F i)).Nonempty :=
  nonempty_interior_of_iUnion_of_closed hc hU

theorem clopen_code_coordinates {X : Type*} [TopologicalSpace X]
    (U : ℕ → Set X) (hU : ∀ i, IsClopen (U i)) :
    Continuous (fun x i => (U i).boolIndicator x) :=
  continuous_pi (fun i => (continuous_boolIndicator_iff_isClopen _).2 (hU i))

#print axioms countable_closed_cover_interior
#print axioms clopen_code_coordinates
