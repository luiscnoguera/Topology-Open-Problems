import P81CoverColor
import P81RectangleTransfers

namespace P81CoverBook
open Set Topology TopologicalSpace FunctionCertificates DirectSplitting TestSpaceCertificates
open P80CoverSelection P81CoverColor

variable {X L : Type} [TopologicalSpace X] [TopologicalSpace L]

private theorem opens_sSup_coe (S : Set (Opens X)) :
    (↑(sSup S) : Set X) = ⋃₀ ((fun u : Opens X => (u : Set X)) '' S) := by
  rw [Opens.coe_sSup, Set.sUnion_image]

def opensBad (H : Set (Set X)) : Set (Opens X) := {v | (v : Set X) ∉ H}

theorem compactFamily_coverClosed {H : Set (Set X)} (h : CompactFamily H) :
    CoverClosed (opensBad H) := by
  classical
  constructor
  · intro u v huv hv hu
    exact hv (h.2.1 _ hu _ v.isOpen huv)
  · intro S hfin hgood
    change (↑(sSup S) : Set X) ∈ H at hgood
    rw [opens_sSup_coe] at hgood
    obtain ⟨F, hFS, hFH⟩ := h.2.2 _ (by rintro _ ⟨v, _, rfl⟩; exact v.isOpen) hgood
    have hex : ∀ w : F, ∃ v : Opens X, v ∈ S ∧ (v : Set X) = w.1 :=
      fun w => hFS w w.2
    choose lift hlS hl using hex
    let T := F.attach.image lift
    have ht : (↑T : Set (Opens X)) ⊆ S := by
      intro v hv
      obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hv
      exact hlS w
    have hT : ((fun u : Opens X => (u : Set X)) '' (↑T : Set (Opens X))) = ↑F := by
      ext v
      constructor
      · rintro ⟨u, hu, rfl⟩
        obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hu
        change (↑(lift w) : Set X) ∈ F
        rw [hl w]
        exact w.2
      · intro hv
        exact ⟨lift ⟨v,hv⟩, Finset.mem_image.mpr ⟨⟨v,hv⟩,Finset.mem_attach _ _,rfl⟩,
          hl ⟨v,hv⟩⟩
    have hn := hfin T ht
    change (↑(sSup (↑T : Set (Opens X))) : Set X) ∉ H at hn
    rw [opens_sSup_coe, hT] at hn
    exact hn hFH

def opensGood (bad : Set (Opens X)) : Set (Set X) :=
  (fun u : Opens X => (u : Set X)) '' badᶜ

theorem mem_opensGood (bad : Set (Opens X)) (v : Opens X) :
    (v : Set X) ∈ opensGood bad ↔ v ∉ bad := by
  constructor
  · rintro ⟨u, hu, he⟩
    have h : u = v := SetLike.coe_injective he
    simpa [h] using hu
  · intro h
    exact ⟨v,h,rfl⟩

theorem coverClosed_compactFamily {bad : Set (Opens X)} (h : CoverClosed bad) :
    CompactFamily (opensGood bad) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨u, _, rfl⟩
    exact u.isOpen
  · rintro _ ⟨u, hu, rfl⟩ V hV hUV
    exact (mem_opensGood bad ⟨V,hV⟩).2 (fun hv => hu (h.1 hUV hv))
  · intro C hc hC
    let S : Set (Opens X) := {v | (v : Set X) ∈ C}
    have he : (fun v : Opens X => (v : Set X)) '' S = C := by
      ext v
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact hu
      · intro hv
        exact ⟨⟨v,hc v hv⟩,hv,rfl⟩
    have hgood : sSup S ∉ bad := by
      apply (mem_opensGood bad _).1
      rwa [opens_sSup_coe, he]
    by_contra! hn
    apply hgood
    apply h.2
    intro T hTS
    by_contra hnT
    have hgoodT := (mem_opensGood bad _).2 hnT
    rw [opens_sSup_coe] at hgoodT
    let F := T.image (fun v : Opens X => (v : Set X))
    have heT : (fun v : Opens X => (v : Set X)) '' (↑T : Set (Opens X)) = ↑F := by
      simp [F]
    rw [heT] at hgoodT
    exact hn F (by
      intro u hu
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hu
      exact hTS hv) hgoodT

def obs {n : ℕ} (W : Fin n → Set ℝ) (hw : ∀ i, IsOpen (W i))
    (i : Fin n) (f : C(X,ℝ)) : Opens X :=
  ⟨f ⁻¹' W i, (hw i).preimage f.continuous⟩

def ColoredSeparates (B : Set C(X,ℝ)) : Prop :=
  ∀ f ∉ B, ∃ (n : ℕ) (W : Fin n → Set ℝ) (hw : ∀ i, IsOpen (W i)),
    ColorBarrier B (obs W hw) f

theorem colored_iff_scottSeparates (B : Set C(X,ℝ)) :
    ColoredSeparates B ↔ P81Rect.ScottSeparates B := by
  classical
  constructor
  · intro h f hf
    obtain ⟨n, W, hw, hcolor⟩ := h f hf
    obtain ⟨bad, hb, hfail⟩ := (packet_iff_color B (obs W hw) f).2 hcolor
    let T := Finset.univ.image (fun i : Fin n => (opensGood (bad i), W i))
    refine ⟨T, ?_, ?_, ?_⟩
    · intro t ht
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
      exact ⟨coverClosed_compactFamily ((coverClosed_iff_directedClosed _).2 (hb i).1), hw i⟩
    · intro t ht
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
      exact (mem_opensGood (bad i) (obs W hw i f)).2 (hb i).2
    · intro g hg hgb
      obtain ⟨i, hi⟩ := hfail ⟨g,hgb⟩
      have ht : (opensGood (bad i), W i) ∈ T :=
        Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
      exact (mem_opensGood (bad i) (obs W hw i g)).1 (hg _ ht) hi
  · intro h f hf
    obtain ⟨T, hT, hPass, hsep⟩ := h f hf
    let e := T.equivFin.symm
    let W : Fin T.card → Set ℝ := fun i => (e i).1.2
    have hw : ∀ i, IsOpen (W i) := fun i => (hT _ (e i).2).2
    refine ⟨T.card, W, hw, (packet_iff_color B (obs W hw) f).1 ?_⟩
    refine ⟨fun i => opensBad (e i).1.1, ?_, ?_⟩
    · intro i
      refine ⟨(coverClosed_iff_directedClosed _).1
        (compactFamily_coverClosed (hT _ (e i).2).1), ?_⟩
      exact fun hfBad => hfBad (hPass _ (e i).2)
    · intro g
      by_contra! hn
      apply hsep g.1 _ g.2
      intro t ht
      obtain ⟨i, hi⟩ := e.surjective ⟨t,ht⟩
      have hmem : (g.1 ⁻¹' (e i).1.2) ∈ (e i).1.1 := by
        exact not_not.mp (hn i)
      simpa only [hi] using hmem

def QCoverColor (p : L → X) : Prop :=
  Continuous p ∧ Function.Surjective p ∧
    ∀ B : Set C(X,ℝ), P81Rect.PatchStep p B ⊆ B → ColoredSeparates B

theorem qcoverColor_iff_qrect (p : L → X) : QCoverColor p ↔ P81Rect.QRect p := by
  simp only [QCoverColor, P81Rect.QRect, colored_iff_scottSeparates]

structure CoverPresentation (X : Type) [TopologicalSpace X] where
  source : Type
  topology : TopologicalSpace source
  regular : @RegularSpace source topology
  localCompact : @LocallyCompactSpace source topology
  hausdorff : @T2Space source topology
  map : source → X
  good : @QCoverColor X source _ topology map

theorem P81_cover_book : isTopology X ℝ = Natural (Concrete X ℝ) ↔
    Nonempty (CoverPresentation X) := by
  rw [P81Rect.P81_book]
  constructor
  · rintro ⟨P⟩
    letI : TopologicalSpace P.source := P.topology
    exact ⟨⟨P.source,P.topology,P.regular,P.localCompact,P.hausdorff,P.map,
      (qcoverColor_iff_qrect P.map).2 P.good⟩⟩
  · rintro ⟨P⟩
    letI : TopologicalSpace P.source := P.topology
    exact ⟨⟨P.source,P.topology,P.regular,P.localCompact,P.hausdorff,P.map,
      (qcoverColor_iff_qrect P.map).1 P.good⟩⟩

end P81CoverBook

#print axioms P81CoverBook.compactFamily_coverClosed
#print axioms P81CoverBook.coverClosed_compactFamily
#print axioms P81CoverBook.colored_iff_scottSeparates
#print axioms P81CoverBook.qcoverColor_iff_qrect
#print axioms P81CoverBook.P81_cover_book
