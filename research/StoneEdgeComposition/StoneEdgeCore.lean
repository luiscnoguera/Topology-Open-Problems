import Mathlib

open Set Filter

namespace StoneEdge

def leftEdge {X : Type*} (t : X × X × X) : X × X := (t.1, t.2.1)
def rightEdge {X : Type*} (t : X × X × X) : X × X := (t.2.1, t.2.2)
def endEdge {X : Type*} (t : X × X × X) : X × X := (t.1, t.2.2)

theorem joint_of_square {X : Type*} (U : Filter (X × X))
    (h : ∀ R ∈ U, ∃ V ∈ U, ∀ x y z,
      (x,y) ∈ V → (y,z) ∈ V → (x,z) ∈ R)
    (w : Ultrafilter (X × X × X))
    (h01 : ∀ R ∈ U, R ∈ w.map leftEdge)
    (h12 : ∀ R ∈ U, R ∈ w.map rightEdge) :
    ∀ R ∈ U, R ∈ w.map endEdge := by
  intro R hR
  obtain ⟨V, hV, hs⟩ := h R hR
  have ha : leftEdge ⁻¹' V ∈ (w : Filter (X × X × X)) := h01 V hV
  have hb : rightEdge ⁻¹' V ∈ (w : Filter (X × X × X)) := h12 V hV
  change endEdge ⁻¹' R ∈ (w : Filter (X × X × X))
  apply Filter.mem_of_superset (Filter.inter_mem ha hb)
  rintro ⟨x,y,z⟩ hxyz
  exact hs x y z hxyz.1 hxyz.2

theorem square_of_joint {X : Type*} (U : Filter (X × X))
    (h : ∀ w : Ultrafilter (X × X × X),
      (∀ R ∈ U, R ∈ w.map leftEdge) →
      (∀ R ∈ U, R ∈ w.map rightEdge) →
      ∀ R ∈ U, R ∈ w.map endEdge) :
    ∀ R ∈ U, ∃ V ∈ U, ∀ x y z,
      (x,y) ∈ V → (y,z) ∈ V → (x,z) ∈ R := by
  classical
  intro R hR
  by_contra hn
  push_neg at hn
  let F : Filter (X × X × X) :=
    Filter.comap leftEdge U ⊓ Filter.comap rightEdge U ⊓
      Filter.principal (endEdge ⁻¹' Rᶜ)
  have hnb : NeBot F := by
    refine Filter.neBot_iff.mpr ?_
    intro hb
    have he : (∅ : Set (X × X × X)) ∈ F := Filter.empty_mem_iff_bot.mpr hb
    obtain ⟨A, hA, B, hB, hAB⟩ := Filter.mem_inf_iff.mp he
    obtain ⟨C, hC, D, hD, hCD⟩ := Filter.mem_inf_iff.mp hA
    obtain ⟨P, hP, hPC⟩ := Filter.mem_comap.mp hC
    obtain ⟨Q, hQ, hQD⟩ := Filter.mem_comap.mp hD
    obtain ⟨x,y,z,hxy,hyz,hxz⟩ := hn (P ∩ Q) (Filter.inter_mem hP hQ)
    have hC' : (x,y,z) ∈ C := hPC hxy.1
    have hD' : (x,y,z) ∈ D := hQD hyz.2
    have hA' : (x,y,z) ∈ A := by rw [← hCD]; exact ⟨hC',hD'⟩
    have hB' : (x,y,z) ∈ B := (Filter.mem_principal.mp hB) hxz
    have hE : (x,y,z) ∈ (∅ : Set (X × X × X)) := by
      rw [← hAB]; exact ⟨hA',hB'⟩
    exact hE
  letI : NeBot F := hnb
  let w := Ultrafilter.of F
  have hw : (w : Filter (X × X × X)) ≤ F := Ultrafilter.of_le _
  have h01 : ∀ V ∈ U, V ∈ w.map leftEdge := by
    intro V hV
    change leftEdge ⁻¹' V ∈ (w : Filter (X × X × X))
    exact hw (Filter.mem_inf_of_left (Filter.mem_inf_of_left
      (Filter.mem_comap.mpr ⟨V,hV,Subset.rfl⟩)))
  have h12 : ∀ V ∈ U, V ∈ w.map rightEdge := by
    intro V hV
    change rightEdge ⁻¹' V ∈ (w : Filter (X × X × X))
    exact hw (Filter.mem_inf_of_left (Filter.mem_inf_of_right
      (Filter.mem_comap.mpr ⟨V,hV,Subset.rfl⟩)))
  have hc : endEdge ⁻¹' Rᶜ ∈ (w : Filter (X × X × X)) :=
    hw (Filter.mem_inf_of_right (Filter.mem_principal.mpr Subset.rfl))
  have hr : endEdge ⁻¹' R ∈ (w : Filter (X × X × X)) := h w h01 h12 R hR
  obtain ⟨t, ht, ht'⟩ := w.nonempty_of_mem (Filter.inter_mem hr hc)
  exact ht' ht

/-- Any intersection-stable family has a canonical hull of a point. -/
def hull {S : Type*} (P : Set S → Prop) (A : Set S) : Set S :=
  ⋂₀ {C | P C ∧ A ⊆ C}

theorem subset_hull {S : Type*} (P : Set S → Prop) (A : Set S) :
    A ⊆ hull P A := by
  intro x hx
  apply Set.mem_sInter.mpr
  intro C hC
  exact hC.2 hx

theorem hull_le {S : Type*} (P : Set S → Prop) (A C : Set S)
    (hC : P C) (hA : A ⊆ C) : hull P A ⊆ C := by
  intro x hx
  exact Set.mem_sInter.mp hx C ⟨hC,hA⟩

theorem minimal_point_hull {S : Type*} (P : Set S → Prop)
    (D : Set S) (p : S) (hp : p ∉ D)
    (hD : ∀ C, P C → D ⊆ C)
    (hclosed : ∀ A, P (hull P A)) :
    (∀ C, P C → D ⊂ C → C ⊆ hull P {p} → hull P {p} ⊆ C) ↔
    (∀ q ∈ hull P {p}, q ∉ D → p ∈ hull P {q}) := by
  constructor
  · intro h q hq hqD
    have hsub := hull_le P {q} (hull P {p}) (hclosed _) (by
      intro x hx
      simpa only [Set.mem_singleton_iff.mp hx] using hq)
    have hstrict : D ⊂ hull P {q} := by
      apply Set.ssubset_iff_subset_ne.mpr
      refine ⟨hD _ (hclosed _), ?_⟩
      intro he
      apply hqD
      rw [he]
      exact subset_hull P {q} (by simp)
    exact h _ (hclosed _) hstrict hsub (subset_hull P {p} (by simp))
  · intro h C hC hDC hCH
    have hnot : ¬ C ⊆ D := not_subset_of_ssubset hDC
    obtain ⟨q,hq,hqD⟩ := Set.not_subset.mp hnot
    have hpq := h q (hCH hq) hqD
    have hqC := hull_le P {q} C hC (by
      intro x hx
      simpa only [Set.mem_singleton_iff.mp hx] using hq)
    exact hull_le P {p} C hC (by
      intro x hx
      rw [Set.mem_singleton_iff.mp hx]
      exact hqC hpq)

/-- Crossing a single binary cut yields a three-edge path between any endpoints. -/
theorem cut_three_edges {X : Type*} (A : Set X) (R : X → X → Prop)
    (h : ∀ x y, (x ∈ A → y ∈ A) → R x y)
    (a b : X) (ha : a ∈ A) (hb : b ∉ A) (hab : R a b) :
    ∀ x z, ∃ y w, R x y ∧ R y w ∧ R w z := by
  intro x z
  exact ⟨a,b,h x a (fun _ => ha),hab,h b z (fun hba => False.elim (hb hba))⟩

#print axioms joint_of_square
#print axioms square_of_joint
#print axioms subset_hull
#print axioms hull_le
#print axioms minimal_point_hull
#print axioms cut_three_edges

end StoneEdge
