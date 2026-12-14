import Mathlib

open Set Filter
open scoped Topology

namespace CutCapture

variable {X Y G : Type*} [TopologicalSpace X]

/-- A collision filter at a diagonal point yields two distinct convergent
ultrafilters with identical image. -/
theorem collision_ultrafilters (f : X → Y) (A : Set X) (x : X)
    (h : NeBot (𝓝 (x, x) ⊓ 𝓟 {p : X × X |
      f p.1 = f p.2 ∧ p.1 ∈ A ∧ p.2 ∉ A})) :
    ∃ u v : Ultrafilter X, (u : Filter X) ≤ 𝓝 x ∧
      (v : Filter X) ≤ 𝓝 x ∧ u.map f = v.map f ∧ u ≠ v := by
  let R : Set (X × X) := {p | f p.1 = f p.2 ∧ p.1 ∈ A ∧ p.2 ∉ A}
  let L := 𝓝 (x, x) ⊓ 𝓟 R
  letI : NeBot L := h
  let w := Ultrafilter.of L
  have hw : (w : Filter (X × X)) ≤ L := Ultrafilter.of_le _
  have hwN : (w : Filter (X × X)) ≤ 𝓝 (x, x) := hw.trans inf_le_left
  have hwR : R ∈ (w : Filter (X × X)) :=
    (hw.trans inf_le_right) (by simp)
  let u := w.map Prod.fst
  let v := w.map Prod.snd
  have hu : (u : Filter X) ≤ 𝓝 x := by
    change Filter.map Prod.fst (w : Filter (X × X)) ≤ 𝓝 x
    exact (Filter.map_mono hwN).trans
      (show Tendsto Prod.fst (𝓝 (x, x)) (𝓝 x) from continuous_fst.continuousAt)
  have hv : (v : Filter X) ≤ 𝓝 x := by
    change Filter.map Prod.snd (w : Filter (X × X)) ≤ 𝓝 x
    exact (Filter.map_mono hwN).trans
      (show Tendsto Prod.snd (𝓝 (x, x)) (𝓝 x) from continuous_snd.continuousAt)
  have heq : u.map f = v.map f := by
    apply Ultrafilter.eq_of_le
    intro B hB
    change (fun p : X × X => f p.2) ⁻¹' B ∈ (w : Filter (X × X)) at hB
    change (fun p : X × X => f p.1) ⁻¹' B ∈ (w : Filter (X × X))
    apply Filter.mem_of_superset (Filter.inter_mem hwR hB)
    intro p hp
    have he : f p.1 = f p.2 := hp.1.1
    change f p.1 ∈ B
    rw [he]
    exact hp.2
  have hA : A ∈ u := by
    change Prod.fst ⁻¹' A ∈ (w : Filter (X × X))
    exact Filter.mem_of_superset hwR (fun _ hp => hp.2.1)
  have hcA : Aᶜ ∈ v := by
    change Prod.snd ⁻¹' Aᶜ ∈ (w : Filter (X × X))
    exact Filter.mem_of_superset hwR (fun _ hp => hp.2.2)
  refine ⟨u, v, hu, hv, heq, ?_⟩
  intro huv
  rw [huv] at hA
  exact (Ultrafilter.compl_mem_iff_not_mem.mp hcA) hA

/-- If every binary cut can be avoided in some neighborhood, the
image map is injective on ultrafilters converging to that point. -/
theorem unique_of_cut_avoidance (f : X → Y) (x : X)
    (h : ∀ A : Set X, ∃ U ∈ 𝓝 x,
      Disjoint (f '' (U ∩ A)) (f '' (U ∩ Aᶜ)))
    (u v : Ultrafilter X) (hu : (u : Filter X) ≤ 𝓝 x)
    (hv : (v : Filter X) ≤ 𝓝 x) (he : u.map f = v.map f) :
    u = v := by
  apply Ultrafilter.eq_of_le
  intro A hAv
  by_contra hAu
  have hc : Aᶜ ∈ u := Ultrafilter.compl_mem_iff_not_mem.mpr hAu
  obtain ⟨U, hU, hd⟩ := h A
  have h1 : f '' (U ∩ A) ∈ v.map f :=
    Filter.image_mem_map (Filter.inter_mem (hv hU) hAv)
  have h2 : f '' (U ∩ Aᶜ) ∈ u.map f :=
    Filter.image_mem_map (Filter.inter_mem (hu hU) hc)
  rw [he] at h2
  obtain ⟨y, hy1, hy2⟩ := (v.map f).nonempty_of_mem (Filter.inter_mem h1 h2)
  exact (Set.disjoint_left.mp hd) hy1 hy2

omit [TopologicalSpace X] in
/-- The marginal determines an ultrafilter supported on an injective
part of the graph. Used at the free convergence in the counterexample. -/
theorem graph_marginal_unique (p : G → X) (A : Set X)
    (h : Set.InjOn p (p ⁻¹' A)) (u v : Ultrafilter G)
    (hu : A ∈ u.map p) (he : u.map p = v.map p) : u = v := by
  apply Ultrafilter.eq_of_le
  intro B hB
  have hvA : A ∈ v.map p := he ▸ hu
  have hvpre : p ⁻¹' A ∈ v := hvA
  have him : p '' (B ∩ p ⁻¹' A) ∈ v.map p :=
    Filter.image_mem_map (Filter.inter_mem hB hvpre)
  rw [← he] at him
  have himpre : p ⁻¹' (p '' (B ∩ p ⁻¹' A)) ∈ u := him
  have hupre : p ⁻¹' A ∈ u := hu
  apply Filter.mem_of_superset (Filter.inter_mem himpre hupre)
  intro z hz
  obtain ⟨t, ht, htz⟩ := hz.1
  have e : t = z := h ht.2 hz.2 htz
  exact e ▸ ht.1

#print axioms collision_ultrafilters
#print axioms unique_of_cut_avoidance
#print axioms graph_marginal_unique

end CutCapture
