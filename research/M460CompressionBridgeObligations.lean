import Mathlib
set_option warningAsError true
open Set

theorem m460_compl_inter {X I : Type*} (D : I → Set X) :
    (⋂ i, D i)ᶜ = ⋃ i, (D i)ᶜ := by
  show_term bridge_search

theorem m460_union_witness {X I : Type*} (U : I → Set X) (p : X)
    (h : p ∈ ⋃ i, U i) : ∃ i, p ∈ U i := by
  show_term bridge_search

theorem m460_inter_witness {X I : Type*} (D : I → Set X) (p : X)
    (h : p ∈ ⋂ i, D i) : ∀ i, p ∈ D i := by
  show_term bridge_search

#print axioms m460_compl_inter
#print axioms m460_union_witness
#print axioms m460_inter_witness
