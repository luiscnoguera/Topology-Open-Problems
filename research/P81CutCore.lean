import RelationalCertificates

namespace P81Cut
open Set Topology
open FunctionCertificates

variable {X : Type} [TopologicalSpace X]

structure Cut (X : Type) [TopologicalSpace X] where
  lower : ℚ → Set X
  upper : ℚ → Set X
  lower_open : ∀ q, IsOpen (lower q)
  upper_open : ∀ q, IsOpen (upper q)
  lower_nonempty : ∀ x, ∃ q, x ∈ lower q
  upper_nonempty : ∀ x, ∃ q, x ∈ upper q
  lower_mono : ∀ {q r}, q ≤ r → lower r ⊆ lower q
  upper_mono : ∀ {q r}, q ≤ r → upper q ⊆ upper r
  lower_round : ∀ q x, x ∈ lower q → ∃ r, q < r ∧ x ∈ lower r
  upper_round : ∀ q x, x ∈ upper q → ∃ r, r < q ∧ x ∈ upper r
  disjoint : ∀ q r, r ≤ q → Disjoint (lower q) (upper r)
  cover : ∀ q r, q < r → lower q ∪ upper r = univ

def lowerValues (c : Cut X) (x : X) : Set ℝ :=
  (fun q : ℚ => (q : ℝ)) '' {q | x ∈ c.lower q}

noncomputable def value (c : Cut X) (x : X) : ℝ := sSup (lowerValues c x)

theorem lower_nonempty (c : Cut X) (x : X) : (lowerValues c x).Nonempty := by
  obtain ⟨q,hq⟩ := c.lower_nonempty x
  exact ⟨(q : ℝ),⟨q,hq,rfl⟩⟩

theorem upper_bounds_lower (c : Cut X) (x : X) (r : ℚ) (hr : x ∈ c.upper r) :
    ∀ b ∈ lowerValues c x, b ≤ (r : ℝ) := by
  rintro b ⟨q,hq,rfl⟩
  by_contra hn
  have hlt : (r : ℝ) < (q : ℝ) := lt_of_not_ge hn
  have hle : r ≤ q := by exact_mod_cast hlt.le
  exact (Set.disjoint_left.mp (c.disjoint q r hle)) hq hr

theorem lower_bounded (c : Cut X) (x : X) : BddAbove (lowerValues c x) := by
  obtain ⟨r,hr⟩ := c.upper_nonempty x
  exact ⟨(r : ℝ),upper_bounds_lower c x r hr⟩

theorem lower_iff (c : Cut X) (x : X) (q : ℚ) :
    x ∈ c.lower q ↔ (q : ℝ) < value c x := by
  constructor
  · intro hq
    obtain ⟨r,hqr,hr⟩ := c.lower_round q x hq
    have hle : (r : ℝ) ≤ value c x := le_csSup (lower_bounded c x) ⟨r,hr,rfl⟩
    have hlt : (q : ℝ) < (r : ℝ) := by exact_mod_cast hqr
    exact hlt.trans_le hle
  · intro h
    by_contra hn
    have hb : ∀ b ∈ lowerValues c x, b ≤ (q : ℝ) := by
      rintro b ⟨r,hr,rfl⟩
      by_contra hnr
      have hlt : (q : ℝ) < (r : ℝ) := lt_of_not_ge hnr
      have hle : q ≤ r := by exact_mod_cast hlt.le
      exact hn (c.lower_mono hle hr)
    exact (not_le_of_gt h) (csSup_le (lower_nonempty c x) hb)

theorem upper_iff (c : Cut X) (x : X) (q : ℚ) :
    x ∈ c.upper q ↔ value c x < (q : ℝ) := by
  constructor
  · intro hq
    obtain ⟨r,hrq,hr⟩ := c.upper_round q x hq
    have hle : value c x ≤ (r : ℝ) :=
      csSup_le (lower_nonempty c x) (upper_bounds_lower c x r hr)
    have hlt : (r : ℝ) < (q : ℝ) := by exact_mod_cast hrq
    exact hle.trans_lt hlt
  · intro h
    obtain ⟨r,hr1,hr2⟩ := exists_rat_btwn h
    have hrq : r < q := by exact_mod_cast hr2
    have hn : x ∉ c.lower r := by
      intro hx
      exact (not_lt_of_ge hr1.le) ((lower_iff c x r).mp hx)
    have hc : x ∈ c.lower r ∪ c.upper q := by
      rw [c.cover r q hrq]
      exact mem_univ _
    exact hc.resolve_left hn

theorem value_continuous (c : Cut X) : Continuous (value c) := by
  apply continuous_def.mpr
  intro W hW
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨e,he,hsub⟩ := Metric.isOpen_iff.mp hW (value c x) hx
  obtain ⟨q,hq1,hq2⟩ := exists_rat_btwn (show value c x - e < value c x by linarith)
  obtain ⟨r,hr1,hr2⟩ := exists_rat_btwn (show value c x < value c x + e by linarith)
  have ho : IsOpen (c.lower q ∩ c.upper r) := (c.lower_open q).inter (c.upper_open r)
  have hxc : x ∈ c.lower q ∩ c.upper r := ⟨(lower_iff c x q).mpr hq2,(upper_iff c x r).mpr hr1⟩
  apply Filter.mem_of_superset (ho.mem_nhds hxc)
  intro y hy
  apply hsub
  rw [Metric.mem_ball,Real.dist_eq]
  apply abs_lt.mpr
  have hyl := (lower_iff c y q).mp hy.1
  have hyu := (upper_iff c y r).mp hy.2
  constructor <;> linarith

theorem cut_reconstruction (c : Cut X) :
    ∃ f : C(X,ℝ), ∀ q : ℚ, c.lower q = f ⁻¹' Ioi (q : ℝ) ∧
      c.upper q = f ⁻¹' Iio (q : ℝ) := by
  refine ⟨⟨value c,value_continuous c⟩,?_⟩
  intro q
  constructor
  · ext x
    exact lower_iff c x q
  · ext x
    exact upper_iff c x q

theorem cut_unique (f g : C(X,ℝ))
    (h : ∀ q : ℚ, f ⁻¹' Ioi (q : ℝ) = g ⁻¹' Ioi (q : ℝ)) : f = g := by
  ext x
  apply le_antisymm
  · by_contra hn
    obtain ⟨q,hqg,hqf⟩ := exists_rat_btwn (lt_of_not_ge hn)
    have hx : x ∈ f ⁻¹' Ioi (q : ℝ) := hqf
    rw [h q] at hx
    exact (not_lt_of_ge hqg.le) hx
  · by_contra hn
    obtain ⟨q,hqf,hqg⟩ := exists_rat_btwn (lt_of_not_ge hn)
    have hx : x ∈ g ⁻¹' Ioi (q : ℝ) := hqg
    rw [← h q] at hx
    exact (not_lt_of_ge hqf.le) hx

/-- Finite range refinement from an arbitrary cover, before specializing
to the countable rational-interval basis. -/
theorem finite_range_refine (H : Set (Set X)) (hH : CompactFamily H)
    (f : C(X,ℝ)) (C : Set (Set ℝ)) (hC : ∀ V ∈ C, IsOpen V)
    (hU : f ⁻¹' ⋃₀ C ∈ H) :
    ∃ F : Finset (Set ℝ), (∀ V ∈ F, V ∈ C) ∧ f ⁻¹' ⋃₀ (↑F : Set (Set ℝ)) ∈ H := by
  classical
  let B : Set (Set X) := (fun V : Set ℝ => f ⁻¹' V) '' C
  have hB : ∀ V ∈ B, IsOpen V := by
    rintro V ⟨W,hW,rfl⟩
    exact (hC W hW).preimage f.continuous
  have he : ⋃₀ B = f ⁻¹' ⋃₀ C := by
    ext x
    constructor
    · rintro ⟨V,⟨W,hW,rfl⟩,hx⟩
      exact mem_sUnion.mpr ⟨W,hW,hx⟩
    · intro hx
      obtain ⟨W,hW,hxW⟩ := mem_sUnion.mp hx
      exact mem_sUnion.mpr ⟨f ⁻¹' W,⟨W,hW,rfl⟩,hxW⟩
  obtain ⟨G,hG,hGH⟩ := hH.2.2 B hB (he.symm ▸ hU)
  have hr (V : G) : ∃ W ∈ C, f ⁻¹' W = V.val := hG V.val V.property
  choose pick hp hpe using hr
  let F := G.attach.image pick
  refine ⟨F,?_,?_⟩
  · intro W hW
    obtain ⟨V,_,rfl⟩ := Finset.mem_image.mp hW
    exact hp V
  · have he' : f ⁻¹' ⋃₀ (↑F : Set (Set ℝ)) = ⋃₀ (↑G : Set (Set X)) := by
      ext x
      constructor
      · intro hx
        obtain ⟨W,hWF,hxW⟩ := mem_sUnion.mp hx
        obtain ⟨V,_,rfl⟩ := Finset.mem_image.mp hWF
        exact mem_sUnion.mpr ⟨V.val,V.property,by rw [← hpe V]; exact hxW⟩
      · intro hx
        obtain ⟨V,hVG,hxV⟩ := mem_sUnion.mp hx
        let v : G := ⟨V,hVG⟩
        exact mem_sUnion.mpr ⟨pick v,Finset.mem_image.mpr ⟨v,Finset.mem_attach _ _,rfl⟩,
          by change x ∈ f ⁻¹' pick v; rw [hpe v]; exact hxV⟩
    rw [he']
    exact hGH

#print axioms lower_nonempty
#print axioms upper_bounds_lower
#print axioms lower_bounded
#print axioms lower_iff
#print axioms upper_iff
#print axioms value_continuous
#print axioms cut_reconstruction
#print axioms cut_unique
#print axioms finite_range_refine
end P81Cut
