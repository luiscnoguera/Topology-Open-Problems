import Mathlib

open Set Filter

namespace StoneDescent

universe u v w z

/-- Prescribed compatible ultrafilters amalgamate on the actual set pullback. -/
theorem compatible_amalgamation {A : Type u} {B : Type v} {Y : Type w}
    (f : A → Y) (g : B → Y) (a : Ultrafilter A) (b : Ultrafilter B)
    (h : a.map f = b.map g) :
    ∃ c : Ultrafilter {p : A × B // f p.1 = g p.2},
      c.map (fun p => p.val.1) = a ∧ c.map (fun p => p.val.2) = b := by
  let P := {p : A × B // f p.1 = g p.2}
  let l : P → A := fun p => p.val.1
  let r : P → B := fun p => p.val.2
  let F := Filter.comap l (a : Filter A) ⊓ Filter.comap r (b : Filter B)
  have hnb : NeBot F := by
    refine Filter.neBot_iff.mpr ?_
    intro hb
    have he : (∅ : Set P) ∈ F := Filter.empty_mem_iff_bot.mpr hb
    obtain ⟨S, hS, T, hT, hST⟩ := Filter.mem_inf_iff.mp he
    obtain ⟨U, hU, hUS⟩ := Filter.mem_comap.mp hS
    obtain ⟨V, hV, hVT⟩ := Filter.mem_comap.mp hT
    have hu : f '' U ∈ a.map f := Filter.image_mem_map hU
    have hv : g '' V ∈ b.map g := Filter.image_mem_map hV
    rw [← h] at hv
    obtain ⟨y, hyu, hyv⟩ := (a.map f).nonempty_of_mem (Filter.inter_mem hu hv)
    obtain ⟨x, hx, hxy⟩ := hyu
    obtain ⟨t, ht, hty⟩ := hyv
    let p : P := ⟨(x,t), hxy.trans hty.symm⟩
    have hp : p ∈ S ∩ T := ⟨hUS hx, hVT ht⟩
    rw [← hST] at hp
    exact hp
  letI : NeBot F := hnb
  let c := Ultrafilter.of F
  have hc : (c : Filter P) ≤ F := Ultrafilter.of_le _
  refine ⟨c, ?_, ?_⟩
  · apply Ultrafilter.eq_of_le
    change Filter.map l (c : Filter P) ≤ (a : Filter A)
    exact Filter.map_le_iff_le_comap.mpr (hc.trans inf_le_left)
  · apply Ultrafilter.eq_of_le
    change Filter.map r (c : Filter P) ≤ (b : Filter B)
    exact Filter.map_le_iff_le_comap.mpr (hc.trans inf_le_right)

/-- A single label carries the original base and the full family of binary cuts. -/
def code {Z : Type u} {Y : Type v} {I : Type w}
    (g : Z → Y) (A : I → Set Z) (z : Z) : Y × Set I :=
  (g z, {i | z ∈ A i})

theorem coded_base {Z : Type u} {Y : Type v} {I : Type w}
    (g : Z → Y) (A : I → Set Z) (u v : Ultrafilter Z)
    (h : u.map (code g A) = v.map (code g A)) : u.map g = v.map g := by
  apply Ultrafilter.eq_of_le
  intro T hT
  change g ⁻¹' T ∈ v at hT
  change g ⁻¹' T ∈ u
  have ht : (Prod.fst ⁻¹' T : Set (Y × Set I)) ∈ v.map (code g A) := hT
  rw [← h] at ht
  exact ht

theorem coded_cut {Z : Type u} {Y : Type v} {I : Type w}
    (g : Z → Y) (A : I → Set Z) (u v : Ultrafilter Z)
    (h : u.map (code g A) = v.map (code g A)) (i : I) :
    A i ∈ u ↔ A i ∈ v := by
  let T : Set (Y × Set I) := {p | i ∈ p.2}
  change T ∈ u.map (code g A) ↔ T ∈ v.map (code g A)
  rw [h]

/-- Compression preserves a missing witness when every competing lift lies
in some indexed slice and each slice has a separating binary cut. -/
theorem coded_missing {Z : Type u} {Y : Type v} {I : Type w}
    (g : Z → Y) (A : I → Set Z) (E : I → Set (Ultrafilter Y))
    (D : Set (Ultrafilter Z)) (u : Ultrafilter Z)
    (hcover : ∀ v ∈ D, ∃ i, v.map g ∈ E i)
    (hsep : ∀ i, u.map g ∈ E i →
      A i ∈ u ∧ ∀ v ∈ D, v.map g ∈ E i → A i ∉ v) :
    u.map (code g A) ∉ (fun v : Ultrafilter Z => v.map (code g A)) '' D := by
  rintro ⟨v, hv, he⟩
  obtain ⟨i, hi⟩ := hcover v hv
  have hb := coded_base g A u v he.symm
  have hui : u.map g ∈ E i := by rw [hb]; exact hi
  obtain ⟨hu, hn⟩ := hsep i hui
  exact hn v hv hi ((coded_cut g A u v he.symm i).mp hu)

/-- Image commutes with a slice pulled back from the target. -/
theorem slice_image {A : Type u} {B : Type v} (f : A → B)
    (D : Set A) (H : Set B) :
    f '' D ∩ H = f '' (D ∩ f ⁻¹' H) := by
  ext b
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, hb⟩
    exact ⟨a, ⟨ha, hb⟩, rfl⟩
  · rintro ⟨a, ⟨ha, hh⟩, rfl⟩
    exact ⟨⟨a, ha, rfl⟩, hh⟩

#print axioms compatible_amalgamation
#print axioms coded_base
#print axioms coded_cut
#print axioms coded_missing
#print axioms slice_image

end StoneDescent
