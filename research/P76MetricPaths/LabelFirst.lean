import LocalRecovery

open Set Topology TopologicalSpace FunctionCertificates P76Components
open P76PerfectRecovery P76LocalRecovery

namespace P76LabelFirst
set_option autoImplicit false
set_option warningAsError true
-- Handwritten candidate, not compiled in this session.
variable {X B Z : Type*} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace Z]

/-- The same W, the same L, and the same K in both observations. -/
theorem recovery_from_two_tests (q : X → B) (H : Set (Set X))
    (hH : CompactFamily H) (U W K : Set X) (L : Set B)
    (hK : IsCompact K) (hKU : K ⊆ U)
    (h1 : ∀ O : Set B, IsOpen O → L ⊆ O → W ∩ q ⁻¹' O ∈ H)
    (h2 : ∀ G : Set X, IsOpen G → K ⊆ G →
      ∃ O : Set B, IsOpen O ∧ L ⊆ O ∧ W ∩ q ⁻¹' O ⊆ G) :
    ∃ C : Set X, IsCompact C ∧ C ⊆ U ∧
      ∀ G : Set X, IsOpen G → C ⊆ G → G ∈ H := by
  refine ⟨K,hK,hKU,?_⟩
  intro G hG hKG
  obtain ⟨O,hO,hLO,hsub⟩ := h2 G hG hKG
  exact hH.2.1 _ (h1 O hO hLO) G hG hsub

/-- Countable open intersection (the P-space axiom). -/
def PSpace (B : Type*) [TopologicalSpace B] : Prop :=
  ∀ O : ℕ → Set B, (∀ n, IsOpen (O n)) → IsOpen (⋂ n, O n)

/-- The uniformization uses only countable intersections of open neighbourhoods.
Clopen neighbourhoods may be substituted when a clopen basis is available. -/
theorem uniform_thinning (q : X → B) (hq : Continuous q) (hP : PSpace B)
    (H : Set (Set X)) (hH : CompactFamily H) (V : Set X) (L : Set B)
    (W : ℕ → Set X) (hW : ∀ n, IsOpen (W n)) (hm : Monotone W)
    (C : Set B) (hC : IsOpen C) (hLC : L ⊆ C)
    (hcover : V ∩ q ⁻¹' C ⊆ ⋃ n, W n)
    (hWV : ∀ n, W n ⊆ V)
    (hgen : ∀ O : Set B, IsOpen O → L ⊆ O → V ∩ q ⁻¹' O ∈ H) :
    ∃ n, ∀ O : Set B, IsOpen O → L ⊆ O → W n ∩ q ⁻¹' O ∈ H := by
  classical
  by_contra hn
  push_neg at hn
  choose O hOo hOL hbad using hn
  let R : Set B := C ∩ ⋂ n, O n
  have hR : IsOpen R := hC.inter (hP O hOo)
  have hLR : L ⊆ R := fun b hb => ⟨hLC hb,mem_iInter.mpr (fun n => hOL n hb)⟩
  have hRO (n : ℕ) : R ⊆ O n := fun b hb => mem_iInter.mp hb.2 n
  let T : ℕ → Set X := fun n => W n ∩ q ⁻¹' R
  have hT (n : ℕ) : IsOpen (T n) := (hW n).inter (hR.preimage hq)
  have he : ⋃₀ (range T) = V ∩ q ⁻¹' R := by
    ext x
    constructor
    · rintro ⟨A,⟨n,rfl⟩,hx⟩
      exact ⟨hWV n hx.1,hx.2⟩
    · intro hx
      have hxc : x ∈ V ∩ q ⁻¹' C := ⟨hx.1,hx.2.1⟩
      obtain ⟨n,hxn⟩ := mem_iUnion.mp (hcover hxc)
      exact mem_sUnion.mpr ⟨T n,⟨n,rfl⟩,hxn,hx.2⟩
  obtain ⟨F,hF,hFH⟩ := hH.2.2 (range T)
    (by rintro A ⟨n,rfl⟩; exact hT n) (he.symm ▸ hgen R hR hLR)
  have hrep (A : F) : ∃ n : ℕ, T n = A.val := hF A.val A.property
  choose r hr using hrep
  let n : ℕ := F.attach.sup r
  have hsub : ⋃₀ (↑F : Set (Set X)) ⊆ W n ∩ q ⁻¹' (O n) := by
    intro x hx
    obtain ⟨A,hAF,hxA⟩ := mem_sUnion.mp hx
    let a : F := ⟨A,hAF⟩
    have hxa : x ∈ T (r a) := by rw [hr a]; exact hxA
    have hra : r a ≤ n := Finset.le_sup (f := r) (Finset.mem_attach F a)
    exact ⟨hm hra hxa.1,hRO n hxa.2⟩
  exact hbad n (hH.2.1 _ hFH _ ((hW n).inter ((hOo n).preimage hq)) hsub)

/-- Relative compact neighbourhoods in a fibre, expressed with ambient opens.
This is a standard formulation of local compactness of closed fibres in a
Hausdorff space; it does not require an ambient compact neighbourhood. -/
def FibreLocalCompact (q : X → B) : Prop :=
  ∀ b : B, ∀ x ∈ q ⁻¹' ({b} : Set B),
    ∃ C O : Set X, IsCompact C ∧ C ⊆ q ⁻¹' ({b} : Set B) ∧
      IsOpen O ∧ x ∈ O ∧ O ∩ q ⁻¹' ({b} : Set B) ⊆ C

/-- Ambient-open countable subcovers of closed subsets of Lindelöf fibres.
Empty sets can pad a finite subcover. The premise on the open family
includes empty membership precisely to allow this. -/
def FibreLindelof (q : X → B) : Prop :=
  ∀ b : B, ∀ D : Set X, IsClosed D → D ⊆ q ⁻¹' ({b} : Set B) →
    ∀ S : Set (Set X), (∀ E ∈ S, IsOpen E) → ∅ ∈ S → D ⊆ ⋃₀ S →
      ∃ E : ℕ → Set X, (∀ n, E n ∈ S) ∧ D ⊆ ⋃ n, E n

/-- Compact trace on finitely many prescribed labels, not on the whole base. -/
theorem compact_trace_neighbour [RegularSpace X] [T2Space X] [T1Space B]
    (q : X → B) (hq : Continuous q) (hl : FibreLocalCompact q)
    (L : Set B) (hL : L.Finite) {x : X} (hx : x ∈ q ⁻¹' L) :
    ∃ E : Set X, IsOpen E ∧ x ∈ E ∧ IsCompact (closure E ∩ q ⁻¹' L) := by
  let b := q x
  obtain ⟨C,O,hC,hCF,hO,hxO,hOC⟩ := hl b x (mem_singleton b)
  have hcut : IsClosed (L \ ({b} : Set B)) := (hL.subset diff_subset).isClosed
  let P : Set X := O ∩ (q ⁻¹' (L \ ({b} : Set B)))ᶜ
  have hP : IsOpen P := hO.inter (hcut.preimage hq).isOpen_compl
  have hxP : x ∈ P := ⟨hxO,by simp [b]⟩
  obtain ⟨E,hE,hcl⟩ := (hasBasis_opens_closure x).mem_iff.mp (hP.mem_nhds hxP)
  refine ⟨E,hE.2,hE.1,?_⟩
  have hsub : closure E ∩ q ⁻¹' L ⊆ C := by
    intro y hy
    have hyP := hcl hy.1
    have hyb : q y ∈ ({b} : Set B) := by
      by_contra hn
      exact hyP.2 ⟨hy.2,hn⟩
    exact hOC ⟨hyP.1,hyb⟩
  have he : closure E ∩ q ⁻¹' L = C ∩ closure E := by
    ext y
    constructor
    · intro hy
      exact ⟨hsub hy,hy.1⟩
    · intro hy
      have hyb : q y = b := mem_singleton_iff.mp (hCF hy.1)
      exact ⟨hy.2,hyb.symm ▸ hx⟩
  rw [he]
  exact hC.inter_right isClosed_closure

theorem compact_trace_union (q : X → B) (L : Set B) (E F : Set X)
    (hE : IsCompact (closure E ∩ q ⁻¹' L))
    (hF : IsCompact (closure F ∩ q ⁻¹' L)) :
    IsCompact (closure (E ∪ F) ∩ q ⁻¹' L) := by
  rw [closure_union,union_inter_distrib_right]
  exact hE.union hF

/-- Countable cover of the closed trace over a finite label set.
The compact-trace quality is common to all selected opens. -/
theorem finite_trace_cover [RegularSpace X] [T2Space X] [T1Space B]
    (q : X → B) (hq : Continuous q) (hl : FibreLocalCompact q)
    (hc : FibreLindelof q) (D : Set X) (hD : IsClosed D)
    (L : Set B) (hL : L.Finite) :
    ∃ E : ℕ → Set X, (∀ n, IsOpen (E n) ∧ IsCompact (closure (E n) ∩ q ⁻¹' L)) ∧
      D ∩ q ⁻¹' L ⊆ ⋃ n, E n := by
  classical
  let S : Set (Set X) := {E | IsOpen E ∧ IsCompact (closure E ∩ q ⁻¹' L)}
  have hSopen (E : Set X) (hE : E ∈ S) : IsOpen E := hE.1
  have hSempty : (∅ : Set X) ∈ S := by simp [S]
  have hSunion (E F : Set X) (hE : E ∈ S) (hF : F ∈ S) : E ∪ F ∈ S :=
    ⟨hE.1.union hF.1,compact_trace_union q L E F hE.2 hF.2⟩
  have hsingle (b : B) (hb : b ∈ L) :
      ∃ E : ℕ → Set X, (∀ n, E n ∈ S) ∧
        D ∩ q ⁻¹' ({b} : Set B) ⊆ ⋃ n, E n := by
    apply hc b _ (hD.inter (isClosed_singleton.preimage hq)) inter_subset_right
      S hSopen hSempty
    intro x hx
    have hxL : x ∈ q ⁻¹' L := (mem_singleton_iff.mp hx.2).symm ▸ hb
    obtain ⟨E,hE,hxE,hK⟩ := compact_trace_neighbour q hq hl L hL hxL
    exact mem_sUnion.mpr ⟨E,⟨hE,hK⟩,hxE⟩
  have hfin (F : Finset B) (hF : (↑F : Set B) ⊆ L) :
      ∃ E : ℕ → Set X, (∀ n, E n ∈ S) ∧
        D ∩ q ⁻¹' (↑F : Set B) ⊆ ⋃ n, E n := by
    induction F using Finset.induction_on with
    | empty =>
      refine ⟨fun _ => ∅,fun _ => hSempty,?_⟩
      simp
    | @insert b F hbF ih =>
      have hbL := hF (Finset.mem_insert_self b F)
      obtain ⟨E,hES,hEc⟩ := hsingle b hbL
      obtain ⟨G,hGS,hGc⟩ := ih (fun _ hx => hF (Finset.mem_insert_of_mem hx))
      refine ⟨fun n => E n ∪ G n,fun n => hSunion _ _ (hES n) (hGS n),?_⟩
      intro x hx
      rcases Finset.mem_insert.mp hx.2 with he | hm
      · obtain ⟨n,hn⟩ := mem_iUnion.mp (hEc ⟨hx.1,mem_singleton_iff.mpr he⟩)
        exact mem_iUnion.mpr ⟨n,Or.inl hn⟩
      · obtain ⟨n,hn⟩ := mem_iUnion.mp (hGc ⟨hx.1,hm⟩)
        exact mem_iUnion.mpr ⟨n,Or.inr hn⟩
  obtain ⟨E,hES,hcov⟩ := hfin hL.toFinset (by simp)
  refine ⟨E,hES,?_⟩
  simpa using hcov

def running (E : ℕ → Set X) : ℕ → Set X
  | 0 => E 0
  | n+1 => running E n ∪ E (n+1)

theorem running_mono (E : ℕ → Set X) : Monotone (running E) := by
  apply monotone_nat_of_le_succ
  intro n
  exact subset_union_left

theorem running_contains (E : ℕ → Set X) (n : ℕ) : E n ⊆ running E n := by
  cases n with
  | zero => exact subset_rfl
  | succ n => exact subset_union_right

theorem running_trace (q : X → B) (L : Set B) (E : ℕ → Set X)
    (hE : ∀ n, IsOpen (E n) ∧ IsCompact (closure (E n) ∩ q ⁻¹' L)) :
    ∀ n, IsOpen (running E n) ∧ IsCompact (closure (running E n) ∩ q ⁻¹' L) := by
  intro n
  induction n with
  | zero => exact hE 0
  | succ n ih =>
    exact ⟨ih.1.union (hE (n+1)).1,
      compact_trace_union q L _ _ ih.2 (hE (n+1)).2⟩

/-- The second obligation is recovered from a compact closure trace at the
already fixed labels and closedness of q, not from a compact carrier. -/
theorem closed_trace_recovers (q : X → B) (hc : IsClosedMap q)
    (W G : Set X) (L : Set B) (hG : IsOpen G)
    (hKG : closure W ∩ q ⁻¹' L ⊆ G) :
    ∃ O : Set B, IsOpen O ∧ L ⊆ O ∧ W ∩ q ⁻¹' O ⊆ G := by
  let O : Set B := (q '' (closure W \ G))ᶜ
  have hO : IsOpen O := (hc _ (isClosed_closure.inter hG.isClosed_compl)).isOpen_compl
  refine ⟨O,hO,?_,?_⟩
  · intro b hb hbad
    obtain ⟨x,hx,rfl⟩ := hbad
    exact hx.2 (hKG ⟨hx.1,hb⟩)
  · intro x hx
    by_contra hn
    exact hx.2 ⟨x,⟨subset_closure hx.1,hn⟩,rfl⟩

/-- Produce both requested obligations AFTER L is fixed. -/
theorem label_first_pair [RegularSpace X] [T2Space X] [T1Space B]
    (q : X → B) (hq : Continuous q) (hc : IsClosedMap q)
    (hP : PSpace B) (hl : FibreLocalCompact q) (hlin : FibreLindelof q)
    (H : Set (Set X)) (hH : CompactFamily H) (U V : Set X)
    (hVo : IsOpen V) (hclU : closure V ⊆ U) (L : Set B) (hL : L.Finite)
    (hgen : ∀ O : Set B, IsOpen O → L ⊆ O → V ∩ q ⁻¹' O ∈ H) :
    ∃ W K : Set X, IsOpen W ∧ W ⊆ V ∧ IsCompact K ∧ K ⊆ U ∧
      (∀ O : Set B, IsOpen O → L ⊆ O → W ∩ q ⁻¹' O ∈ H) ∧
      (∀ G : Set X, IsOpen G → K ⊆ G →
        ∃ O : Set B, IsOpen O ∧ L ⊆ O ∧ W ∩ q ⁻¹' O ⊆ G) := by
  obtain ⟨E,hE,hcov⟩ := finite_trace_cover q hq hl hlin
    (closure V) isClosed_closure L hL
  let A := running E
  have hA := running_trace q L E hE
  let C : Set B := (q '' (closure V \ ⋃ n, A n))ᶜ
  have hC : IsOpen C := (hc _ (isClosed_closure.inter
    (isOpen_iUnion (fun n => (hA n).1)).isClosed_compl)).isOpen_compl
  have hLC : L ⊆ C := by
    intro b hb hbad
    obtain ⟨x,hx,rfl⟩ := hbad
    obtain ⟨n,hn⟩ := mem_iUnion.mp (hcov ⟨hx.1,hb⟩)
    exact hx.2 (mem_iUnion.mpr ⟨n,running_contains E n hn⟩)
  let W : ℕ → Set X := fun n => V ∩ A n
  have hWo (n : ℕ) : IsOpen (W n) := hVo.inter (hA n).1
  have hWm : Monotone W := fun _ _ h x hx => ⟨hx.1,running_mono E h hx.2⟩
  have hcover : V ∩ q ⁻¹' C ⊆ ⋃ n, W n := by
    intro x hx
    have hxA : x ∈ ⋃ n, A n := by
      by_contra hn
      exact hx.2 ⟨x,⟨subset_closure hx.1,hn⟩,rfl⟩
    obtain ⟨n,hn⟩ := mem_iUnion.mp hxA
    exact mem_iUnion.mpr ⟨n,hx.1,hn⟩
  obtain ⟨n,h1⟩ := uniform_thinning q hq hP H hH V L W hWo hWm
    C hC hLC hcover (fun _ => inter_subset_left) hgen
  let K : Set X := closure (W n) ∩ q ⁻¹' L
  have hK : IsCompact K := by
    have he : K = (closure (A n) ∩ q ⁻¹' L) ∩ closure (W n) := by
      ext x
      constructor
      · intro hx
        exact ⟨⟨closure_mono (show W n ⊆ A n from inter_subset_right) hx.1,hx.2⟩,hx.1⟩
      · intro hx
        exact ⟨hx.2,hx.1.2⟩
    rw [he]
    exact (hA n).2.inter_right isClosed_closure
  have hKU : K ⊆ U := fun x hx =>
    hclU (closure_mono (show W n ⊆ V from inter_subset_left) hx.1)
  refine ⟨W n,K,hWo n,inter_subset_left,hK,hKU,h1,?_⟩
  intro G hG hKG
  exact closed_trace_recovers q hc (W n) G L hG hKG

theorem consonant_label_first [RegularSpace X] [T2Space X] [T1Space B]
    (q : X → B) (hq : Continuous q) (hc : IsClosedMap q)
    (hP : PSpace B) (hfinite : ∀ L : Set B, IsCompact L → L.Finite)
    (hl : FibreLocalCompact q) (hlin : FibreLindelof q) (hB : Consonant B) :
    Consonant X := by
  intro H hH U hU
  obtain ⟨V,hVH,hclU⟩ := shrink_family H hH U hU
  have hVo := hH.1 V hVH
  let T : Set B → Set X := fun O => V ∩ q ⁻¹' O
  have hT : ∀ C : Set (Set B), T (⋃₀ C) = ⋃₀ (T '' C) := by
    intro C
    ext x
    constructor
    · intro hx
      obtain ⟨O,hO,hxO⟩ := mem_sUnion.mp hx.2
      exact mem_sUnion.mpr ⟨T O,⟨O,hO,rfl⟩,hx.1,hxO⟩
    · rintro ⟨O,⟨P,hP,rfl⟩,hx⟩
      exact ⟨hx.1,mem_sUnion.mpr ⟨P,hP,hx.2⟩⟩
  let M := transport T H
  have hM : CompactFamily M := transport_compact T
    (fun O hO => hVo.inter (hO.preimage hq))
    (fun _ _ h x hx => ⟨hx.1,h hx.2⟩) hT H hH
  have htop : (univ : Set B) ∈ M := by
    refine ⟨isOpen_univ,?_⟩
    simpa [T] using hVH
  obtain ⟨L,hL,_,hgen⟩ := hB M hM univ htop
  have htest (O : Set B) (hO : IsOpen O) (hLO : L ⊆ O) :
      V ∩ q ⁻¹' O ∈ H := (hgen O hO hLO).2
  obtain ⟨W,K,_,_,hK,hKU,h1,h2⟩ := label_first_pair q hq hc hP hl hlin
    H hH U V hVo hclU L (hfinite L hL) htest
  exact recovery_from_two_tests q H hH U W K L hK hKU h1 h2

/-- The old open descent is unchanged. Compact finiteness of the Hausdorff
P-base is an explicit input here (proved in the manuscript). -/
theorem label_first_detector [RegularSpace X] [T2Space X] [T1Space B]
    (q : X → B) (hq : Continuous q) (ho : IsOpenMap q)
    (hc : IsClosedMap q) (hs : Function.Surjective q)
    (hP : PSpace B) (hfinite : ∀ L : Set B, IsCompact L → L.Finite)
    (hl : FibreLocalCompact q) (hlin : FibreLindelof q)
    (hb : ClopenBasis B) (p r : Z) (W : Set Z)
    (hW : IsOpen W) (hp : p ∈ W) (hr : r ∉ W) :
    coTopology X Z = isTopology X Z ↔ Consonant X := by
  constructor
  · intro h
    exact consonant_label_first q hq hc hP hfinite hl hlin
      ((clopen_domain_detector hb p r W hW hp hr).mp (open_descend q hq ho hs h))
  · exact consonance_all_targets

#print axioms recovery_from_two_tests
#print axioms uniform_thinning
#print axioms compact_trace_neighbour
#print axioms compact_trace_union
#print axioms finite_trace_cover
#print axioms running_mono
#print axioms running_contains
#print axioms running_trace
#print axioms closed_trace_recovers
#print axioms label_first_pair
#print axioms consonant_label_first
#print axioms label_first_detector

end P76LabelFirst
