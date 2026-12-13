import Mathlib

open Set Topology Filter

namespace P25ElementaryLifts
set_option autoImplicit false
set_option warningAsError true

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Abstract part of Eisworth's anchoring lemma. The elementary-model
construction of these anchors is a written set-theoretic argument. -/
def Anchored (q : X → Y) (H : X → Set X → Set X) : Prop :=
  ∀ y z : Y, z ≠ y →
    ∃ p : X, ∃ V : Set X, IsOpen V ∧ p ∈ V ∧
      Disjoint V (q ⁻¹' {y}) ∧ q ⁻¹' {z} ⊆ H p V

def MNOperator (H : X → Set X → Set X) : Prop :=
  (∀ x U, IsOpen U → x ∈ U → IsOpen (H x U) ∧ x ∈ H x U ∧ H x U ⊆ U) ∧
  (∀ x y U V, IsOpen U → IsOpen V → x ∈ U → y ∈ V →
    x ∉ V → y ∉ U → Disjoint (H x U) (H y V))

omit [TopologicalSpace Y] in
/-- A pair of points in one fibre has protected open rectangles:
a second fibre cannot visit both of the protected regions. -/
theorem protected_pair [T2Space X] (q : X → Y)
    (H : X → Set X → Set X) (hH : MNOperator H) (ha : Anchored q H)
    (x y : X) (hxy : x ≠ y) (he : q x = q y) :
    ∃ P Q : Set X, IsOpen P ∧ IsOpen Q ∧ x ∈ P ∧ y ∈ Q ∧
      ∀ a ∈ P, ∀ b ∈ Q, q a = q b → q a = q x := by
  classical
  obtain ⟨U,V,hU,hV,hx,hy,hd⟩ := t2_separation hxy
  have hx' := hH.1 x U hU hx
  have hy' := hH.1 y V hV hy
  refine ⟨H x U,H y V,hx'.1,hy'.1,hx'.2.1,hy'.2.1,?_⟩
  intro a haP b hbQ hab
  by_contra hn
  obtain ⟨p,W,hWo,hp,hdis,hcover⟩ := ha (q x) (q a) hn
  have hxW : x ∉ W := fun h => Set.disjoint_left.mp hdis h (by simp)
  have hyW : y ∉ W := fun h => Set.disjoint_left.mp hdis h (mem_singleton_iff.mpr he.symm)
  have hap : a ∈ H p W := hcover (by simp)
  have hbp : b ∈ H p W := hcover (by simp [hab])
  have hpU : p ∈ U := by
    by_cases h : p ∈ U
    · exact h
    · exact False.elim (Set.disjoint_left.mp (hH.2 x p U W hU hWo hx hp hxW h) haP hap)
  have hpV : p ∈ V := by
    by_cases h : p ∈ V
    · exact h
    · exact False.elim (Set.disjoint_left.mp (hH.2 y p V W hV hWo hy hp hyW h) hbQ hbp)
  exact Set.disjoint_left.mp hd hpU hpV

/-- Compactness of the equal-label relation turns local protection into
a finite set of crossing labels. -/
theorem finite_crossings [T2Space X] [T2Space Y]
    (q : X → Y) (hq : Continuous q)
    (H : X → Set X → Set X) (hH : MNOperator H) (ha : Anchored q H)
    (A B : Set X) (hA : IsCompact A) (hB : IsCompact B) (hd : Disjoint A B) :
    (q '' A ∩ q '' B).Finite := by
  classical
  let R : Set (X × X) := (A ×ˢ B) ∩ {p | q p.1 = q p.2}
  have hR : IsCompact R := (hA.prod hB).inter_right
    (isClosed_eq (hq.comp continuous_fst) (hq.comp continuous_snd))
  have hex (p : R) : ∃ P Q : Set X, IsOpen P ∧ IsOpen Q ∧
      p.val.1 ∈ P ∧ p.val.2 ∈ Q ∧
      ∀ a ∈ P, ∀ b ∈ Q, q a = q b → q a = q p.val.1 := by
    apply protected_pair q H hH ha p.val.1 p.val.2
    · intro he
      exact Set.disjoint_left.mp hd p.property.1.1 (he.symm ▸ p.property.1.2)
    · exact p.property.2
  choose P Q hP hQ hx hy hlocal using hex
  let O : R → Set (X × X) := fun p => P p ×ˢ Q p
  have hOo (p : R) : IsOpen (O p) := (hP p).prod (hQ p)
  have hcov : R ⊆ ⋃ p, O p := by
    intro p hp
    exact mem_iUnion.mpr ⟨⟨p,hp⟩,hx ⟨p,hp⟩,hy ⟨p,hp⟩⟩
  obtain ⟨F,hF⟩ := hR.elim_finite_subcover O hOo hcov
  apply (F.finite_toSet.image (fun p : R => q p.val.1)).subset
  rintro z ⟨⟨a,haA,haq⟩,⟨b,hbB,hbq⟩⟩
  have hab : q a = q b := haq.trans hbq.symm
  have hp : (a,b) ∈ R := ⟨⟨haA,hbB⟩,hab⟩
  obtain ⟨p,hp'⟩ := mem_iUnion.mp (hF hp)
  obtain ⟨hpF,hpO⟩ := mem_iUnion.mp hp'
  exact ⟨p,hpF,(hlocal p a hpO.1 b hpO.2 hab).symm.trans haq⟩

def FullyClosed (q : X → Y) : Prop :=
  ∀ A B : Set X, IsCompact A → IsCompact B → Disjoint A B →
    (q '' A ∩ q '' B).Finite

theorem model_fully_closed [T2Space X] [T2Space Y]
    (q : X → Y) (hq : Continuous q)
    (H : X → Set X → Set X) (hH : MNOperator H) (ha : Anchored q H) :
    FullyClosed q :=
  fun A B hA hB hd => finite_crossings q hq H hH ha A B hA hB hd

/-- Finiteness is inherited by a factor of the same quotient. -/
theorem fully_closed_factor [CompactSpace X] [T2Space Y]
    [TopologicalSpace Z] (p : X → Y) (r : Y → Z)
    (hp : Continuous p) (hs : Function.Surjective p)
    (hf : FullyClosed (r ∘ p)) : FullyClosed r := by
  intro A B hA hB hd
  have hAp : IsCompact (p ⁻¹' A) := (hA.isClosed.preimage hp).isCompact
  have hBp : IsCompact (p ⁻¹' B) := (hB.isClosed.preimage hp).isCompact
  have hdp : Disjoint (p ⁻¹' A) (p ⁻¹' B) :=
    Set.disjoint_left.mpr (fun x hx hy => Set.disjoint_left.mp hd hx hy)
  have hfin := hf _ _ hAp hBp hdp
  have he (D : Set Y) : (r ∘ p) '' (p ⁻¹' D) = r '' D := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨p x,hx,rfl⟩
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨x,rfl⟩ := hs y
      exact ⟨x,hy,rfl⟩
  rwa [he A,he B] at hfin

omit [TopologicalSpace Y] in
/-- One protected visit per label: all other visits use a continuous
section. Fully closedness makes large insertions locally finite at cuts. -/
theorem one_visit_control (q : X → Y) (hf : FullyClosed q)
    {L : Type*} [TopologicalSpace L] [T1Space L]
    (f : L → Y) (s : Y → X) (hs : Continuous (s ∘ f))
    (hqs : Function.RightInverse s q) (visit : Y → L)
    (t : L) (O V : Set X) (hV : IsOpen V)
    (htV : s (f t) ∈ V) (hVO : closure V ⊆ O)
    (hvc : IsCompact (closure V)) (hoc : IsCompact Oᶜ) :
    ∃ N : Set L, IsOpen N ∧ t ∈ N ∧
      ∀ u ∈ N, u ≠ t → ∀ x : X,
        q x = f u → (u = visit (f u) ∨ x = s (f u)) → x ∈ O := by
  classical
  have hd : Disjoint (closure V) Oᶜ :=
    Set.disjoint_left.mpr (fun x hx ho => ho (hVO hx))
  let E := q '' closure V ∩ q '' Oᶜ
  have hE : E.Finite := hf _ _ hvc hoc hd
  let Bad := (visit '' E) \ {t}
  have hBad : Bad.Finite := (hE.image visit).subset diff_subset
  let N := (s ∘ f) ⁻¹' V ∩ Badᶜ
  refine ⟨N,(hV.preimage hs).inter hBad.isClosed.isOpen_compl,⟨htV,by simp [Bad]⟩,?_⟩
  intro u hu hut x hqx hvisit
  by_contra hxo
  have hsV : s (f u) ∈ V := hu.1
  have hse : q (s (f u)) = f u := hqs _
  have hlabel : f u ∈ E :=
    ⟨⟨s (f u),subset_closure hsV,hse⟩,⟨x,hxo,hqx⟩⟩
  rcases hvisit with h | h
  · exact hu.2 ⟨⟨f u,hlabel,h.symm⟩,hut⟩
  · exact hxo (h ▸ hVO (subset_closure hsV))

/-- A single boundary point of each fibre gives a continuous section.
The fibre is closed and the set outside its interior is the boundary. -/
theorem section_from_ports (q : X → Y) (s : Y → X)
    (hqs : Function.RightInverse s q) (hc : IsClosedMap q)
    (hp : ∀ y : Y, (q ⁻¹' {y}) \ interior (q ⁻¹' {y}) ⊆ {s y}) :
    Continuous s := by
  classical
  apply continuous_def.mpr
  intro O hO
  rw [isOpen_iff_mem_nhds]
  intro y hy
  let K : Set X := q ⁻¹' {y}
  let V : Set X := O ∪ interior K
  have hVo : IsOpen V := hO.union isOpen_interior
  have hKV : K ⊆ V := by
    intro x hx
    by_cases h : x ∈ interior K
    · exact Or.inr h
    · have he : x = s y := mem_singleton_iff.mp (hp y ⟨hx,h⟩)
      exact Or.inl (he.symm ▸ hy)
  let N : Set Y := (q '' Vᶜ)ᶜ
  have hNo : IsOpen N := (hc _ hVo.isClosed_compl).isOpen_compl
  have hyN : y ∈ N := by
    rintro ⟨x,hx,he⟩
    exact hx (hKV (by simpa [K] using he))
  apply Filter.mem_of_superset (hNo.mem_nhds hyN)
  intro z hz
  by_cases he : z = y
  · exact he.symm ▸ hy
  · have hsV : s z ∈ V := by
      by_contra hn
      exact hz ⟨s z,hn,hqs z⟩
    rcases hsV with h | h
    · exact h
    · have hsK : s z ∈ K := interior_subset h
      have hzq : q (s z) = y := by simpa [K] using hsK
      exact (he ((hqs z).symm.trans hzq)).elim

/-- Interleaving arrivals into an ordered source cannot have two
different limits. This is the abstract obstruction to monotone lifts. -/
theorem interleaved_lub {L : Type*} [LinearOrder L]
    (a b : ℕ → L) (c : L)
    (h : ∀ n, a n ≤ b n ∧ b n ≤ a (n+1))
    (ha : IsLUB (range a) c) :
    IsLUB (range b) c := by
  constructor
  · rintro x ⟨n,rfl⟩
    exact (h n).2.trans (ha.1 ⟨n+1,rfl⟩)
  · intro z hz
    apply ha.2
    rintro x ⟨n,rfl⟩
    exact (h n).1.trans (hz ⟨n,rfl⟩)

theorem interleaved_images {L : Type*} [LinearOrder L] [TopologicalSpace L]
    [OrderTopology L] {T : Type*} [TopologicalSpace T] [T2Space T]
    (a b : ℕ → L) (c : L) (g : L → T) (hg : Continuous g)
    (h : ∀ n, a n ≤ b n ∧ b n ≤ a (n+1))
    (ha : IsLUB (range a) c)
    (x y : T) (hx : Tendsto (g ∘ a) atTop (𝓝 x))
    (hy : Tendsto (g ∘ b) atTop (𝓝 y)) : x = y := by
  have ham : Monotone a := monotone_nat_of_le_succ
    (fun n => (h n).1.trans (h n).2)
  have hbm : Monotone b := monotone_nat_of_le_succ
    (fun n => (h n).2.trans (h (n+1)).1)
  have hta := (hg.continuousAt (x := c)).tendsto.comp (tendsto_atTop_isLUB ham ha)
  have htb := (hg.continuousAt (x := c)).tendsto.comp
    (tendsto_atTop_isLUB hbm (interleaved_lub a b c h ha))
  exact (tendsto_nhds_unique hx hta).trans (tendsto_nhds_unique hy htb).symm

#print axioms protected_pair
#print axioms finite_crossings
#print axioms model_fully_closed
#print axioms fully_closed_factor
#print axioms one_visit_control
#print axioms section_from_ports
#print axioms interleaved_lub
#print axioms interleaved_images

end P25ElementaryLifts
