import RegionalEscape

open Set Topology TopologicalSpace FunctionCertificates
open P76DirectObservation P76TraceInterior P76RegionalEscape

namespace P76MaskConvergence
set_option autoImplicit false
set_option warningAsError true

variable {X : Type*} [TopologicalSpace X]

/-- We only need detection of clopens by their compact restrictions.
Every k-space has this property. -/
def CompactClopenDetection (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ D : Set X, (∀ K : Set X, IsCompact K →
    ∃ E : Set X, IsOpen E ∧ IsClosed E ∧ D ∩ K = E ∩ K) →
    IsOpen D ∧ IsClosed D

/-- Compact-open convergence for continuous characteristic functions. -/
def MaskConverges (C : ℕ → Set X) (D : Set X) : Prop :=
  ∀ K : Set X, IsCompact K → ∃ N : ℕ, ∀ n ≥ N, C n ∩ K = D ∩ K

def ScottConverges (V : ℕ → Set X) (U : Set X) : Prop :=
  ∀ H : Set (Set X), CompactFamily H → U ∈ H →
    ∃ N : ℕ, ∀ n ≥ N, V n ∈ H

def tailMask (C : ℕ → Set X) (D : Set X) (m : ℕ) : Set X :=
  {x | x ∈ D ∧ ∀ n ≥ m, x ∈ C n}

def finiteMask (C : ℕ → Set X) (D : Set X) (m : ℕ) : ℕ → Set X
  | 0 => D
  | n+1 => if m ≤ n then finiteMask C D m n ∩ C n else finiteMask C D m n

omit [TopologicalSpace X] in
theorem mem_finiteMask (C : ℕ → Set X) (D : Set X) (m N : ℕ) (x : X) :
    x ∈ finiteMask C D m N ↔ x ∈ D ∧ ∀ n < N, m ≤ n → x ∈ C n := by
  induction N with
  | zero => simp [finiteMask]
  | succ N ih =>
    by_cases hm : m ≤ N
    · rw [finiteMask,if_pos hm]
      constructor
      · intro hx
        obtain ⟨hD,hall⟩ := ih.mp hx.1
        refine ⟨hD,?_⟩
        intro n hn hmn
        by_cases he : n = N
        · rw [he]
          exact hx.2
        · exact hall n (by omega) hmn
      · intro hx
        exact ⟨ih.mpr ⟨hx.1,fun n hn hmn => hx.2 n (by omega) hmn⟩,
          hx.2 N (by omega) hm⟩
    · rw [finiteMask,if_neg hm]
      constructor
      · intro hx
        obtain ⟨hD,hall⟩ := ih.mp hx
        exact ⟨hD,fun n hn hmn => hall n (by omega) hmn⟩
      · intro hx
        exact ih.mpr ⟨hx.1,fun n hn hmn => hx.2 n (by omega) hmn⟩

theorem finiteMask_clopen (C : ℕ → Set X) (D : Set X) (m : ℕ)
    (hC : ∀ n, IsOpen (C n) ∧ IsClosed (C n))
    (hD : IsOpen D ∧ IsClosed D) :
    ∀ N, IsOpen (finiteMask C D m N) ∧ IsClosed (finiteMask C D m N) := by
  intro N
  induction N with
  | zero => exact hD
  | succ N ih =>
    by_cases hm : m ≤ N
    · rw [finiteMask,if_pos hm]
      exact ⟨ih.1.inter (hC N).1,ih.2.inter (hC N).2⟩
    · rw [finiteMask,if_neg hm]
      exact ih

theorem tail_clopen (hk : CompactClopenDetection X)
    (C : ℕ → Set X) (D : Set X)
    (hC : ∀ n, IsOpen (C n) ∧ IsClosed (C n))
    (hD : IsOpen D ∧ IsClosed D) (hc : MaskConverges C D) (m : ℕ) :
    IsOpen (tailMask C D m) ∧ IsClosed (tailMask C D m) := by
  apply hk
  intro K hK
  obtain ⟨N,hN⟩ := hc K hK
  refine ⟨finiteMask C D m N,(finiteMask_clopen C D m hC hD N).1,
    (finiteMask_clopen C D m hC hD N).2,?_⟩
  ext x
  constructor
  · intro hx
    exact ⟨(mem_finiteMask C D m N x).mpr
      ⟨hx.1.1,fun n _ hn => hx.1.2 n hn⟩,hx.2⟩
  · intro hx
    obtain ⟨hxD,hxF⟩ := (mem_finiteMask C D m N x).mp hx.1
    refine ⟨⟨hxD,?_⟩,hx.2⟩
    intro n hn
    by_cases hlt : n < N
    · exact hxF n hlt hn
    · have hh : x ∈ D ∩ K := ⟨hxD,hx.2⟩
      rw [← hN n (by omega)] at hh
      exact hh.1

omit [TopologicalSpace X] in
theorem tail_mono (C : ℕ → Set X) (D : Set X) : Monotone (tailMask C D) :=
  fun _ _ h _ hx => ⟨hx.1,fun n hn => hx.2 n (h.trans hn)⟩

theorem tail_union (C : ℕ → Set X) (D : Set X) (hc : MaskConverges C D) :
    ⋃ n, tailMask C D n = D := by
  ext x
  constructor
  · intro hx
    obtain ⟨n,hn⟩ := mem_iUnion.mp hx
    exact hn.1
  · intro hx
    obtain ⟨N,hN⟩ := hc {x} isCompact_singleton
    refine mem_iUnion.mpr ⟨N,hx,?_⟩
    intro n hn
    have hh : x ∈ D ∩ {x} := ⟨hx,mem_singleton x⟩
    rw [← hN n hn] at hh
    exact hh.1

/-- Sequential joint masking: the fixed tail need only pass one Scott test. -/
theorem sequential_masking (hk : CompactClopenDetection X)
    (H : Set (Set X)) (hH : CompactFamily H)
    (V C : ℕ → Set X) (U D : Set X)
    (hV : ∀ n, IsOpen (V n)) (hU : IsOpen U)
    (hC : ∀ n, IsOpen (C n) ∧ IsClosed (C n))
    (hD : IsOpen D ∧ IsClosed D)
    (hv : ScottConverges V U) (hc : MaskConverges C D) (hgood : U ∩ D ∈ H) :
    ∃ N : ℕ, ∀ n ≥ N, V n ∩ C n ∈ H := by
  classical
  let T : ℕ → Set X := fun n => U ∩ tailMask C D n
  have hTo (n : ℕ) : IsOpen (T n) := hU.inter (tail_clopen hk C D hC hD hc n).1
  have he : ⋃₀ (range T) = U ∩ D := by
    ext x
    constructor
    · rintro ⟨G,⟨n,rfl⟩,hx⟩
      exact ⟨hx.1,hx.2.1⟩
    · intro hx
      have hxD : x ∈ ⋃ n, tailMask C D n := by rw [tail_union C D hc]; exact hx.2
      obtain ⟨n,hn⟩ := mem_iUnion.mp hxD
      exact mem_sUnion.mpr ⟨T n,⟨n,rfl⟩,hx.1,hn⟩
  obtain ⟨F,hF,hFH⟩ := hH.2.2 (range T)
    (by rintro G ⟨n,rfl⟩; exact hTo n) (he.symm ▸ hgood)
  have hrep (G : F) : ∃ n : ℕ, T n = G.val := hF G.val G.property
  choose r hr using hrep
  let m : ℕ := F.attach.sup r
  have hsub : ⋃₀ (↑F : Set (Set X)) ⊆ T m := by
    intro x hx
    obtain ⟨G,hGF,hxG⟩ := mem_sUnion.mp hx
    let g : F := ⟨G,hGF⟩
    have hh : x ∈ T (r g) := by rw [hr g]; exact hxG
    exact ⟨hh.1,tail_mono C D (Finset.le_sup (f := r) (Finset.mem_attach F g)) hh.2⟩
  have hTm : T m ∈ H := hH.2.1 _ hFH _ (hTo m) hsub
  let M : Set (Set X) := {G | IsOpen G ∧ G ∩ tailMask C D m ∈ H}
  have hMo : IsOpen (tailMask C D m) := (tail_clopen hk C D hC hD hc m).1
  have hM : CompactFamily M := by
    refine ⟨fun G hG => hG.1,?_,?_⟩
    · intro G hG P hP hGP
      exact ⟨hP,hH.2.1 _ hG.2 _ (hP.inter hMo)
        (fun x hx => ⟨hGP hx.1,hx.2⟩)⟩
    · intro S hS hmem
      let Q : Set (Set X) := (fun G : Set X => G ∩ tailMask C D m) '' S
      have hQ (G : Set X) (hG : G ∈ Q) : IsOpen G := by
        obtain ⟨P,hP,rfl⟩ := hG
        exact (hS P hP).inter hMo
      have hu : ⋃₀ Q = (⋃₀ S) ∩ tailMask C D m := by
        ext x
        constructor
        · rintro ⟨G,⟨P,hP,rfl⟩,hx⟩
          exact ⟨mem_sUnion.mpr ⟨P,hP,hx.1⟩,hx.2⟩
        · intro hx
          obtain ⟨P,hP,hxP⟩ := mem_sUnion.mp hx.1
          exact mem_sUnion.mpr ⟨P ∩ tailMask C D m,⟨P,hP,rfl⟩,hxP,hx.2⟩
      obtain ⟨G,hG,hGH⟩ := hH.2.2 Q hQ (hu.symm ▸ hmem.2)
      have hp (P : G) : ∃ R ∈ S, R ∩ tailMask C D m = P.val := hG P.val P.property
      choose a ha hae using hp
      let L : Finset (Set X) := G.attach.image a
      have hLS (P : Set X) (hP : P ∈ L) : P ∈ S := by
        obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp hP
        exact ha g
      have hLo : IsOpen (⋃₀ (↑L : Set (Set X))) :=
        isOpen_sUnion (fun P hP => hS P (hLS P hP))
      refine ⟨L,hLS,hLo,hH.2.1 _ hGH _ (hLo.inter hMo) ?_⟩
      intro x hx
      obtain ⟨P,hPG,hxP⟩ := mem_sUnion.mp hx
      let p : G := ⟨P,hPG⟩
      have hh : x ∈ a p ∩ tailMask C D m := by rw [hae p]; exact hxP
      exact ⟨mem_sUnion.mpr ⟨a p,Finset.mem_image.mpr
        ⟨p,Finset.mem_attach _ _,rfl⟩,hh.1⟩,hh.2⟩
  obtain ⟨N,hN⟩ := hv M hM ⟨hU,hTm⟩
  refine ⟨max N m,?_⟩
  intro n hn
  exact hH.2.1 _ (hN n (by omega)).2 _ ((hV n).inter (hC n).1)
    (fun x hx => ⟨hx.1,hx.2.2 n (by omega)⟩)

/-- The increasing finite recuts converge in Scott, with no assumption on
the topology of the lattice of opens. -/
theorem recuts_converge (W : Set X) (hW : IsOpen W)
    (E : ℕ → Set X) (hE : ∀ n, IsOpen (E n)) :
    ScottConverges (fun n => W ∩ P76RegionalEscape.running E n)
      (W ∩ ⋃ n, E n) := by
  classical
  intro H hH hgood
  let V : ℕ → Set X := fun n => W ∩ P76RegionalEscape.running E n
  have hVo (n : ℕ) : IsOpen (V n) := hW.inter (running_open E hE n)
  have hUnion : ⋃₀ (range V) = W ∩ ⋃ n, E n := by
    ext x
    constructor
    · rintro ⟨G,⟨n,rfl⟩,hx⟩
      refine ⟨hx.1,?_⟩
      have hr (n : ℕ) : P76RegionalEscape.running E n ⊆ ⋃ n, E n := by
        induction n with
        | zero => exact empty_subset _
        | succ n ih => exact union_subset ih (subset_iUnion E n)
      exact hr n hx.2
    · intro hx
      obtain ⟨n,hn⟩ := mem_iUnion.mp hx.2
      exact mem_sUnion.mpr ⟨V (n+1),⟨n+1,rfl⟩,hx.1,running_contains E n hn⟩
  obtain ⟨F,hF,hFH⟩ := hH.2.2 (range V)
    (by rintro G ⟨n,rfl⟩; exact hVo n) (hUnion.symm ▸ hgood)
  have hp (G : F) : ∃ n : ℕ, V n = G.val := hF G.val G.property
  choose r hr using hp
  let m := F.attach.sup r
  refine ⟨m,?_⟩
  intro n hn
  apply hH.2.1 _ hFH _ (hVo n)
  intro x hx
  obtain ⟨G,hGF,hxG⟩ := mem_sUnion.mp hx
  let g : F := ⟨G,hGF⟩
  have hh : x ∈ V (r g) := by rw [hr g]; exact hxG
  exact ⟨hh.1,running_mono E ((Finset.le_sup (f := r) (Finset.mem_attach F g)).trans hn) hh.2⟩

/-- The exact fixed-anchor replacement for Eω when the actual masks
converge to an admissible clopen. E1 is used only once, on the closed
part not covered by the recuts. -/
theorem regional_convergent_masks (hk : CompactClopenDetection X)
    (H : Set (Set X)) (hH : CompactFamily H)
    (F A W : Set X)
    (h1 : ∀ Q : Set X, IsClosed Q → Q ⊆ F → Disjoint Q (Hull A) →
      ∃ B : Set X, Mask A B ∧ Disjoint Q B)
    (hW : W ∈ Robust H A) (hWF : closure W ⊆ F)
    (E C : ℕ → Set X) (hE : ∀ n, IsOpen (E n))
    (hcov : closure W ∩ Hull A ⊆ ⋃ n, E n)
    (hC : ∀ n, Mask A (C n)) (D : Set X) (hD : Mask A D)
    (hc : MaskConverges C D) :
    ∃ N : ℕ, ∀ n ≥ N, (W ∩ P76RegionalEscape.running E n) ∩ C n ∈ H := by
  let Q := closure W \\ ⋃ n, E n
  have hQd : Disjoint Q (Hull A) := by
    apply Set.disjoint_left.mpr
    intro x hx hs
    exact hx.2 (hcov ⟨hx.1,hs⟩)
  obtain ⟨B,hB,hQB⟩ := h1 Q (isClosed_closure.sdiff (isOpen_iUnion hE))
    (diff_subset.trans hWF) hQd
  have hmask : Mask A (B ∩ D) :=
    ⟨hB.1.inter hD.1,hB.2.1.inter hD.2.1,subset_inter hB.2.2 hD.2.2⟩
  have hgood : (W ∩ ⋃ n, E n) ∩ D ∈ H := by
    apply hH.2.1 _ (hW.2 (B ∩ D) hmask) _
      ((hW.1.inter (isOpen_iUnion hE)).inter hD.1)
    intro x hx
    refine ⟨⟨hx.1,?_⟩,hx.2.2⟩
    by_contra hn
    exact Set.disjoint_left.mp hQB ⟨subset_closure hx.1,hn⟩ hx.2.1
  exact sequential_masking hk H hH _ C _ D
    (fun n => hW.1.inter (running_open E hE n)) (hW.1.inter (isOpen_iUnion hE))
    (fun n => ⟨(hC n).1,(hC n).2.1⟩) ⟨hD.1,hD.2.1⟩
    (recuts_converge W hW.1 E hE) hc hgood

/-- An abstract product is sequential if every sequentially closed subset of
open/clopen pairs is closed, expressed with the exact neighbourhood bases.
No Scott test H occurs in this structural hypothesis. -/
def SequentialMaskProduct (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ B : Set (Set X × Set X),
    (∀ p ∈ B, IsOpen p.1 ∧ IsOpen p.2 ∧ IsClosed p.2) →
    (∀ V C : ℕ → Set X, ∀ U D : Set X,
      IsOpen U → IsOpen D → IsClosed D →
      (∀ n, (V n,C n) ∈ B) → ScottConverges V U → MaskConverges C D →
      (U,D) ∈ B) →
    ∀ U D : Set X, IsOpen U → IsOpen D → IsClosed D → (U,D) ∉ B →
      ∃ J : Set (Set X), ∃ A : Set X, CompactFamily J ∧ U ∈ J ∧ IsCompact A ∧
        ∀ V ∈ J, ∀ C : Set X, IsOpen C → IsClosed C → C ∩ A = D ∩ A →
          (V,C) ∉ B

theorem sequential_activation (hk : CompactClopenDetection X)
    (hs : SequentialMaskProduct X) (H : Set (Set X)) (hH : CompactFamily H)
    (U : Set X) (hU : U ∈ H) :
    ∃ A : Set X, IsCompact A ∧ U ∈ Core H A := by
  let B : Set (Set X × Set X) :=
    {p | IsOpen p.1 ∧ IsOpen p.2 ∧ IsClosed p.2 ∧ p.1 ∩ p.2 ∉ H}
  have hB (p : Set X × Set X) (hp : p ∈ B) :
      IsOpen p.1 ∧ IsOpen p.2 ∧ IsClosed p.2 := ⟨hp.1,hp.2.1,hp.2.2.1⟩
  have hseq : ∀ V C : ℕ → Set X, ∀ U D : Set X,
      IsOpen U → IsOpen D → IsClosed D →
      (∀ n, (V n,C n) ∈ B) → ScottConverges V U → MaskConverges C D →
      (U,D) ∈ B := by
    intro V C U D hU hDo hDc hbad hv hc
    refine ⟨hU,hDo,hDc,?_⟩
    intro hg
    obtain ⟨N,hN⟩ := sequential_masking hk H hH V C U D
      (fun n => (hbad n).1) hU (fun n => ⟨(hbad n).2.1,(hbad n).2.2.1⟩)
      ⟨hDo,hDc⟩ hv hc hg
    exact (hbad N).2.2.2 (hN N le_rfl)
  have hnot : (U,(univ : Set X)) ∉ B := by
    intro h
    exact h.2.2.2 (by simpa using hU)
  obtain ⟨J,A,hJ,hUJ,hA,hjoint⟩ := hs B hB hseq U univ (hH.1 U hU)
    isOpen_univ isClosed_univ hnot
  refine ⟨A,hA,J,hJ,?_,hUJ⟩
  intro V hV
  refine ⟨hJ.1 V hV,?_⟩
  intro C hC
  by_contra hbad
  have he : C ∩ A = (univ : Set X) ∩ A := by
    rw [univ_inter,inter_eq_right.mpr hC.2.2]
  exact hjoint V hV C hC.1 hC.2.1 he ⟨hJ.1 V hV,hC.1,hC.2.1,hbad⟩

/-- Once A has been selected jointly, any cover of the trace can be
thinned at that very A. No countable mask intersection is assumed. -/
theorem core_regional_thinning (H : Set (Set X)) (hH : CompactFamily H)
    (A W : Set X) (hW : W ∈ Core H A)
    (E : ℕ → Set X) (hE : ∀ n, IsOpen (E n))
    (hcov : W ∩ Hull A ⊆ ⋃ n, E n) :
    ∃ n, W ∩ P76RegionalEscape.running E n ∈ Core H A := by
  classical
  let V : ℕ → Set X := fun n => W ∩ P76RegionalEscape.running E n
  have hJ := core_compact H A
  have hVo (n : ℕ) : IsOpen (V n) :=
    (hJ.1 W hW).inter (running_open E hE n)
  have hUnion : ⋃₀ (range V) = W ∩ ⋃ n, E n := by
    ext x
    constructor
    · rintro ⟨G,⟨n,rfl⟩,hx⟩
      refine ⟨hx.1,?_⟩
      have hr (n : ℕ) : P76RegionalEscape.running E n ⊆ ⋃ n, E n := by
        induction n with
        | zero => exact empty_subset _
        | succ n ih => exact union_subset ih (subset_iUnion E n)
      exact hr n hx.2
    · intro hx
      obtain ⟨n,hn⟩ := mem_iUnion.mp hx.2
      exact mem_sUnion.mpr ⟨V (n+1),⟨n+1,rfl⟩,hx.1,running_contains E n hn⟩
  have hgood : W ∩ ⋃ n, E n ∈ Core H A :=
    core_trace H hH A W _ hW ((hJ.1 W hW).inter (isOpen_iUnion hE))
      (fun x hx => ⟨hx.1,hcov hx⟩)
  obtain ⟨F,hF,hFH⟩ := hJ.2.2 (range V)
    (by rintro G ⟨n,rfl⟩; exact hVo n) (hUnion.symm ▸ hgood)
  have hp (G : F) : ∃ n : ℕ, V n = G.val := hF G.val G.property
  choose r hr using hp
  let m := F.attach.sup r
  refine ⟨m,hJ.2.1 _ hFH _ (hVo m) ?_⟩
  intro x hx
  obtain ⟨G,hGF,hxG⟩ := mem_sUnion.mp hx
  let g : F := ⟨G,hGF⟩
  have hh : x ∈ V (r g) := by rw [hr g]; exact hxG
  exact ⟨hh.1,running_mono E (Finset.le_sup (f := r) (Finset.mem_attach F g)) hh.2⟩

theorem sequential_consonant (hk : CompactClopenDetection X)
    (hs : SequentialMaskProduct X) (hT : TraceConsonant X) :
    Consonant X := by
  intro H hH U hU
  obtain ⟨A,hA,hcore⟩ := sequential_activation hk hs H hH U hU
  exact trace_recover H hH A U hcore (hT A hA)

#print axioms mem_finiteMask
#print axioms finiteMask_clopen
#print axioms tail_clopen
#print axioms tail_mono
#print axioms tail_union
#print axioms sequential_masking
#print axioms recuts_converge
#print axioms regional_convergent_masks
#print axioms sequential_activation
#print axioms core_regional_thinning
#print axioms sequential_consonant

end P76MaskConvergence
