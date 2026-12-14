import Mathlib

open Set Filter

namespace MarginalCapture

variable {A B P Q : Type*}

/-- There exists a coupling of the prescribed marginals which avoids
the graph of any function, if the first marginal is free. -/
theorem off_graph_coupling (s : B → A) (u : Ultrafilter A) (v : Ultrafilter B)
    (hfree : ∀ a : A, ({a} : Set A)ᶜ ∈ u) :
    ∃ W : Ultrafilter (A × B), W.map Prod.fst = u ∧
      W.map Prod.snd = v ∧ {p : A × B | p.1 ≠ s p.2} ∈ W := by
  let F := Filter.comap (Prod.fst : A × B → A) (u : Filter A)
  let G := Filter.comap (Prod.snd : A × B → B) (v : Filter B)
  let R : Set (A × B) := {p | p.1 ≠ s p.2}
  let L := (F ⊓ G) ⊓ 𝓟 R
  have hnb : NeBot L := by
    refine Filter.neBot_iff.mpr ?_
    intro hb
    have he : (∅ : Set (A × B)) ∈ (F ⊓ G) ⊓ 𝓟 R :=
      Filter.empty_mem_iff_bot.mpr hb
    obtain ⟨S, hS, T, hT, hST⟩ := Filter.mem_inf_iff.mp he
    obtain ⟨M, hM, N, hN, hMN⟩ := Filter.mem_inf_iff.mp hS
    obtain ⟨C, hC, hCM⟩ := Filter.mem_comap.mp hM
    obtain ⟨D, hD, hDN⟩ := Filter.mem_comap.mp hN
    obtain ⟨b, hbD⟩ := v.nonempty_of_mem hD
    obtain ⟨a, haC, haNot⟩ := u.nonempty_of_mem (Filter.inter_mem hC (hfree (s b)))
    have hpMN : (a, b) ∈ M ∩ N := ⟨hCM haC, hDN hbD⟩
    have hpS : (a, b) ∈ S := by
      rw [hMN]
      exact hpMN
    have hRT : R ⊆ T := by simpa using hT
    have hpR : (a, b) ∈ R := by simpa [R] using haNot
    have hpST : (a, b) ∈ S ∩ T := ⟨hpS, hRT hpR⟩
    rw [← hST] at hpST
    exact hpST
  letI : NeBot L := hnb
  let W := Ultrafilter.of L
  have hW : (W : Filter (A × B)) ≤ L := Ultrafilter.of_le _
  refine ⟨W, ?_, ?_, ?_⟩
  · apply Ultrafilter.eq_of_le
    change Filter.map Prod.fst (W : Filter (A × B)) ≤ (u : Filter A)
    exact Filter.map_le_iff_le_comap.mpr (hW.trans (inf_le_left.trans inf_le_left))
  · apply Ultrafilter.eq_of_le
    change Filter.map Prod.snd (W : Filter (A × B)) ≤ (v : Filter B)
    exact Filter.map_le_iff_le_comap.mpr (hW.trans (inf_le_left.trans inf_le_right))
  · exact (hW.trans inf_le_right) (by simp [R])

/-- A graph-ultrafilter cannot lift through a source component whose
intersection with its large graph is confined to a small set. -/
theorem component_obstruction (g : P → Q) (C : Set P) (H D : Set Q)
    (W : Ultrafilter Q) (hH : H ∈ W) (hD : D ∉ W)
    (hsub : g '' C ∩ H ⊆ D) :
    ¬ ∃ Z : Ultrafilter P, C ∈ Z ∧ Z.map g = W := by
  rintro ⟨Z, hC, hmap⟩
  have hi : g '' C ∈ Z.map g := Filter.image_mem_map hC
  rw [hmap] at hi
  exact hD (Filter.mem_of_superset (Filter.inter_mem hi hH) hsub)

#print axioms off_graph_coupling
#print axioms component_obstruction

end MarginalCapture
