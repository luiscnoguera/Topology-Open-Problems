import Mathlib

open Set Filter

namespace ChromaticEdge

def leftEdge {X : Type*} (t : X × X × X) : X × X := (t.1, t.2.1)
def rightEdge {X : Type*} (t : X × X × X) : X × X := (t.2.1, t.2.2)
def endEdge {X : Type*} (t : X × X × X) : X × X := (t.1, t.2.2)

def diagonal {X : Type*} : Set (X × X) := {p | p.1 = p.2}

/-- Every relation formed by adding selected direct edges to T remains transitive. -/
theorem transitive_selection {X : Type*} (T E B : Set (X × X))
    (hB : B ⊆ E) (hcomp : ∀ x y z : X, x ≠ y → y ≠ z →
      (x,y) ∈ T ∪ E → (y,z) ∈ T ∪ E → (x,z) ∈ T) :
    ∀ x y z : X, (x,y) ∈ T ∪ B → (y,z) ∈ T ∪ B → (x,z) ∈ T ∪ B := by
  intro x y z hxy hyz
  by_cases h₁ : x = y
  · subst y
    exact hyz
  by_cases h₂ : y = z
  · subst z
    exact hxy
  exact Or.inl (hcomp x y z h₁ h₂
    (union_subset_union Subset.rfl hB hxy) (union_subset_union Subset.rfl hB hyz))

/-- Equal marginals allow two copies of the same ultrafilter of directed
edges to be jointly realized on actual triples. -/
theorem joint_self {X : Type*} (p : Ultrafilter (X × X))
    (hm : p.map Prod.snd = p.map Prod.fst) :
    ∃ w : Ultrafilter (X × X × X),
      w.map leftEdge = p ∧ w.map rightEdge = p := by
  let F := Filter.comap leftEdge (p : Filter (X × X)) ⊓
    Filter.comap rightEdge (p : Filter (X × X))
  have hnb : NeBot F := by
    refine Filter.neBot_iff.mpr ?_
    intro hb
    have he : (∅ : Set (X × X × X)) ∈ F := Filter.empty_mem_iff_bot.mpr hb
    obtain ⟨S,hS,T,hT,hST⟩ := Filter.mem_inf_iff.mp he
    obtain ⟨B,hB,hBS⟩ := Filter.mem_comap.mp hS
    obtain ⟨C,hC,hCT⟩ := Filter.mem_comap.mp hT
    have h₁ : Prod.snd '' B ∈ p.map Prod.snd := Filter.image_mem_map hB
    have h₂ : Prod.fst '' C ∈ p.map Prod.fst := Filter.image_mem_map hC
    rw [← hm] at h₂
    obtain ⟨y,hy₁,hy₂⟩ := (p.map Prod.snd).nonempty_of_mem (Filter.inter_mem h₁ h₂)
    obtain ⟨⟨x,y₁⟩,hxy,hye⟩ := hy₁
    obtain ⟨⟨y₂,z⟩,hyz,hye'⟩ := hy₂
    change y₁ = y at hye
    change y₂ = y at hye'
    subst y₁
    subst y₂
    have ht : (x,y,z) ∈ S ∩ T := ⟨hBS hxy,hCT hyz⟩
    rw [← hST] at ht
    exact ht
  letI : NeBot F := hnb
  let w := Ultrafilter.of F
  have hw : (w : Filter (X × X × X)) ≤ F := Ultrafilter.of_le _
  refine ⟨w, ?_, ?_⟩
  · apply Ultrafilter.eq_of_le
    change Filter.map leftEdge (w : Filter (X × X × X)) ≤ (p : Filter (X × X))
    exact Filter.map_le_iff_le_comap.mpr (hw.trans inf_le_left)
  · apply Ultrafilter.eq_of_le
    change Filter.map rightEdge (w : Filter (X × X × X)) ≤ (p : Filter (X × X))
    exact Filter.map_le_iff_le_comap.mpr (hw.trans inf_le_right)

/-- All entourages of an extension of the base T ∪ B (B in p)
that still omits T must be p-large. -/
theorem extension_in_ultrafilter {A : Type*} (U : Filter A) (p : Ultrafilter A)
    (T : Set A) (hT : T ∉ U) (hbase : ∀ B ∈ p, T ∪ B ∈ U) :
    ∀ R ∈ U, R ∈ p := by
  intro R hR
  by_contra hn
  have hc : Rᶜ ∈ p := Ultrafilter.compl_mem_iff_not_mem.mpr hn
  apply hT
  apply Filter.mem_of_superset (Filter.inter_mem hR (hbase _ hc))
  intro x hx
  rcases hx.2 with ht | hf
  · exact ht
  · exact False.elim (hf hx.1)

/-- The square axiom forces the endpoint ultrafilter to contain
every entourage of the original filter. -/
theorem endpoint_extends {X : Type*} (U : Filter (X × X))
    (p : Ultrafilter (X × X)) (w : Ultrafilter (X × X × X))
    (h₁ : w.map leftEdge = p) (h₂ : w.map rightEdge = p)
    (hU : ∀ R ∈ U, R ∈ p)
    (hsq : ∀ R ∈ U, ∃ S ∈ U, ∀ x y z,
       (x,y) ∈ S → (y,z) ∈ S → (x,z) ∈ R) :
    ∀ R ∈ U, R ∈ w.map endEdge := by
  intro R hR
  obtain ⟨S,hS,hcomp⟩ := hsq R hR
  have ha : S ∈ w.map leftEdge := by rw [h₁]; exact hU _ hS
  have hb : S ∈ w.map rightEdge := by rw [h₂]; exact hU _ hS
  change leftEdge ⁻¹' S ∈ (w : Filter (X × X × X)) at ha
  change rightEdge ⁻¹' S ∈ (w : Filter (X × X × X)) at hb
  change endEdge ⁻¹' R ∈ (w : Filter (X × X × X))
  apply Filter.mem_of_superset (Filter.inter_mem ha hb)
  rintro ⟨x,y,z⟩ hxyz
  exact hcomp x y z hxyz.1 hxyz.2

/-- Forced endpoint in T but outside the diagonal. -/
theorem forced_endpoint {X : Type*} (p : Ultrafilter (X × X))
    (w : Ultrafilter (X × X × X)) (E T : Set (X × X))
    (hE : E ∈ p) (h₁ : w.map leftEdge = p) (h₂ : w.map rightEdge = p)
    (hcomp : ∀ x y z, (x,y) ∈ E → (y,z) ∈ E →
      (x,z) ∈ T ∧ x ≠ z) :
    T ∈ w.map endEdge ∧ diagonalᶜ ∈ w.map endEdge := by
  have ha : E ∈ w.map leftEdge := by rw [h₁]; exact hE
  have hb : E ∈ w.map rightEdge := by rw [h₂]; exact hE
  change leftEdge ⁻¹' E ∈ (w : Filter (X × X × X)) at ha
  change rightEdge ⁻¹' E ∈ (w : Filter (X × X × X)) at hb
  constructor
  · change endEdge ⁻¹' T ∈ (w : Filter (X × X × X))
    apply Filter.mem_of_superset (Filter.inter_mem ha hb)
    rintro ⟨x,y,z⟩ hxyz
    exact (hcomp x y z hxyz.1 hxyz.2).1
  · change endEdge ⁻¹' diagonalᶜ ∈ (w : Filter (X × X × X))
    apply Filter.mem_of_superset (Filter.inter_mem ha hb)
    rintro ⟨x,y,z⟩ hxyz
    exact (hcomp x y z hxyz.1 hxyz.2).2

/-- The direct obstruction: adding T to the filter cannot make
it discrete, because a non-diagonal ultrafilter extends that join. -/
theorem strict_join_nondiscrete {X : Type*}
    (U : Filter (X × X)) (p : Ultrafilter (X × X))
    (E T : Set (X × X))
    (hm : p.map Prod.snd = p.map Prod.fst)
    (hE : E ∈ p) (hT : T ∉ U) (hbase : ∀ B ∈ p, T ∪ B ∈ U)
    (hsq : ∀ R ∈ U, ∃ S ∈ U, ∀ x y z,
       (x,y) ∈ S → (y,z) ∈ S → (x,z) ∈ R)
    (hcomp : ∀ x y z, (x,y) ∈ E → (y,z) ∈ E →
      (x,z) ∈ T ∧ x ≠ z) :
    T ∈ U ⊓ Filter.principal T ∧
    T ∉ U ∧ diagonal ∉ U ⊓ Filter.principal T := by
  obtain ⟨w,h₁,h₂⟩ := joint_self p hm
  have hU := extension_in_ultrafilter U p T hT hbase
  have hq := endpoint_extends U p w h₁ h₂ hU hsq
  obtain ⟨ht,hd⟩ := forced_endpoint p w E T hE h₁ h₂ hcomp
  refine ⟨Filter.mem_inf_of_right (Filter.mem_principal.mpr Subset.rfl), hT, ?_⟩
  intro hdiag
  obtain ⟨R,hR,B,hB,hRB⟩ := Filter.mem_inf_iff.mp hdiag
  have hBq : B ∈ w.map endEdge :=
    Filter.mem_of_superset ht (Filter.mem_principal.mp hB)
  have hdq : diagonal ∈ w.map endEdge := by
    rw [hRB]
    exact Filter.inter_mem (hq R hR) hBq
  exact (Ultrafilter.compl_mem_iff_not_mem.mp hd) hdq

#print axioms transitive_selection
#print axioms joint_self
#print axioms extension_in_ultrafilter
#print axioms endpoint_extends
#print axioms forced_endpoint
#print axioms strict_join_nondiscrete

end ChromaticEdge
