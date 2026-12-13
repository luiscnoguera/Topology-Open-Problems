import RelationalCertificates

open Set Cardinal TopologicalSpace FunctionCertificates FunctionCertificates.Concordance
namespace P68
universe u
noncomputable section
variable {X Z I : Type u} {κ : Cardinal.{u}}

theorem smallUnion (hk : ℵ₀ ≤ κ) {A B : Set X} (ha : #A ≤ κ) (hb : #B ≤ κ) :
    #(A ∪ B : Set X) ≤ κ :=
  (mk_union_le A B).trans ((add_le_add ha hb).trans_eq (add_eq_self hk))

theorem smallMany (hk : ℵ₀ ≤ κ) {F : I → Set X} (hi : #I ≤ κ)
    (h : ∀ i, #(F i) ≤ κ) : #(⋃ i, F i) ≤ κ :=
  (mk_iUnion_le F).trans ((mul_le_mul' hi (ciSup_le' h)).trans_eq (mul_eq_self hk))

theorem smallProduct (hk : ℵ₀ ≤ κ) {A : Set X} {B : Set Z}
    (ha : #A ≤ κ) (hb : #B ≤ κ) : #(A ×ˢ B) ≤ κ := by
  have he : A ×ˢ B = Set.range (fun q : A × B => (q.1.val,q.2.val)) := by
    ext ⟨x,z⟩
    exact ⟨fun h => ⟨(⟨x,h.1⟩,⟨z,h.2⟩),rfl⟩, by rintro ⟨⟨a,b⟩,h⟩; rw [← h]; exact ⟨a.property,b.property⟩⟩
  rw [he]
  apply mk_range_le.trans
  rw [mk_prod, lift_id, lift_id]
  exact (mul_le_mul' ha hb).trans_eq (mul_eq_self hk)

theorem finiteChoices (hk : ℵ₀ ≤ κ) {A : Set I} (ha : #A ≤ κ) :
    #(Finset A) ≤ κ := by
  cases finite_or_infinite A with
  | inl h => exact mk_le_aleph0_iff.mpr (by infer_instance) |>.trans hk
  | inr h => rwa [mk_finset_of_infinite]

theorem smallHull (hk : ℵ₀ ≤ κ) (A : Set I) (ha : #A ≤ κ)
    (F : Finset I → Set I) (hs : ∀ t, #(F t) ≤ κ) :
    ∃ S : Set I, A ⊆ S ∧ #S ≤ κ ∧ ∀ t : Finset I, (↑t : Set I) ⊆ S → F t ⊆ S := by
  classical
  let step : Set I → Set I := fun B =>
    B ∪ ⋃ t : Finset B, F (t.image Subtype.val)
  let D : ℕ → Set I := fun n => step^[n] A
  have hd (n : ℕ) : D (n+1) = step (D n) := Function.iterate_succ_apply' step n A
  have hm : Monotone D := monotone_nat_of_le_succ fun n => by
    rw [hd]; exact subset_union_left
  have hb (n : ℕ) : #(D n) ≤ κ := by
    induction n with
    | zero => exact ha
    | succ n ih =>
      rw [hd]
      exact smallUnion hk ih (smallMany hk (finiteChoices hk ih) (fun _ => hs _))
  refine ⟨⋃ n, D n, subset_iUnion D 0, ?_, ?_⟩
  · have h := mk_iUnion_le_lift D
    simp only [mk_nat, lift_aleph0, lift_id] at h
    simpa using h.trans ((mul_le_mul' hk (ciSup_le' (fun n => by simpa using hb n))).trans_eq (mul_eq_self hk))
  intro t ht
  have ht' : ∃ n, (↑t : Set I) ⊆ D n := by
    clear hs ha hb hd
    induction t using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert a s _ ih =>
      obtain ⟨i,hi⟩ := mem_iUnion.mp (ht (Finset.mem_insert_self a s))
      obtain ⟨j,hj⟩ := ih (fun _ h => ht (Finset.mem_insert_of_mem h))
      refine ⟨max i j, ?_⟩
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact hm (le_max_left _ _) hi
      · exact hm (le_max_right _ _) (hj hy)
  obtain ⟨n,hn⟩ := ht'
  apply subset_trans _ (subset_iUnion D (n+1))
  rw [hd]
  apply subset_union_of_subset_right
  let r := t.attach.image (fun x => (⟨x.val,hn x.property⟩ : D n))
  have he : r.image Subtype.val = t := by
    simp [r, Finset.image_image, Function.comp_def]
  exact he ▸ (show F (r.image Subtype.val) ⊆ ⋃ s : Finset (D n), F (s.image Subtype.val) from
    subset_iUnion (fun s : Finset (D n) => F (s.image Subtype.val)) r)

def sparse (X : Type u) (κ : Cardinal.{u}) (hk : ℵ₀ ≤ κ) : TopologicalSpace X where
  IsOpen U := U.Nonempty → #(Uᶜ : Set X) ≤ κ
  isOpen_univ := by intro _; simp
  isOpen_inter U V hu hv h := by
    rw [compl_inter]
    exact smallUnion hk (hu (h.mono inter_subset_left)) (hv (h.mono inter_subset_right))
  isOpen_sUnion F h := by
    rintro ⟨x,hx⟩
    obtain ⟨U,hu,hxu⟩ := mem_sUnion.mp hx
    exact (mk_le_mk_of_subset (compl_subset_compl.mpr (subset_sUnion_of_mem hu))).trans
      (h U hu ⟨x,hxu⟩)

def probe {A : Type u} (f : A) (S : Set I) (g : Finset I → A) : TopologicalSpace A where
  IsOpen U := f ∈ U → ∃ t : Finset I, (↑t : Set I) ⊆ S ∧
    ∀ r : Finset I, t ⊆ r → (↑r : Set I) ⊆ S → g r ∈ U
  isOpen_univ := fun _ => ⟨∅, by simp, fun _ _ _ => trivial⟩
  isOpen_inter U V hu hv h := by
    classical
    obtain ⟨s,hs,h1⟩ := hu h.1
    obtain ⟨t,ht,h2⟩ := hv h.2
    refine ⟨s ∪ t, by simpa using union_subset hs ht, fun r hr hR => ?_⟩
    exact ⟨h1 r (Finset.union_subset_iff.mp hr).1 hR, h2 r (Finset.union_subset_iff.mp hr).2 hR⟩
  isOpen_sUnion F h hf := by
    obtain ⟨U,hu,hfu⟩ := mem_sUnion.mp hf
    obtain ⟨s,hs,hr⟩ := h U hu hfu
    exact ⟨s,hs,fun r h1 h2 => mem_sUnion.mpr ⟨U,hu,hr r h1 h2⟩⟩

variable [TopologicalSpace X] [TopologicalSpace Z]

def good (f : C(X,Z)) (i : X × Set Z) (g : C(X,Z)) : Prop :=
  IsOpen i.2 → f i.1 ∈ i.2 → g i.1 ∈ i.2

theorem upper [Nonempty X] (hk : ℵ₀ ≤ κ) (hz : #(Set Z) ≤ κ)
    (ho : ∀ U : Set X, IsOpen U ↔ (U.Nonempty → #(Uᶜ : Set X) ≤ κ)) :
    coTopology X Z ≤ splitTopology X Z := by
  classical
  intro U hu
  letI : TopologicalSpace C(X,Z) := coTopology X Z
  apply isOpen_iff_forall_mem_open.mpr
  intro f hf
  apply Classical.byContradiction
  intro hn
  have bad (t : Finset (X × Set Z)) :
      ∃ g : C(X,Z), g ∉ U ∧ ∀ i ∈ t, good f i g := by
    apply Classical.byContradiction
    intro ha
    refine hn ⟨⋂ i ∈ (↑t : Set (X × Set Z)), {g | good f i g}, ?_, ?_, ?_⟩
    · exact fun g h => Classical.byContradiction fun hng => ha ⟨g,hng,fun i hi => mem_iInter₂.mp h i hi⟩
    · apply t.finite_toSet.isOpen_biInter
      intro i _
      by_cases h : IsOpen i.2 ∧ f i.1 ∈ i.2
      · have he : {g | good f i g} = coTest {i.1} i.2 := by
          ext g
          simp [good, h.1, h.2, coTest, MapsTo]
        rw [he]
        exact isOpen_generateFrom_of_mem ⟨_,_,isCompact_singleton,h.1,rfl⟩
      · have he : {g | good f i g} = Set.univ := by
          ext g
          exact iff_true_intro (fun a b => (h ⟨a,b⟩).elim)
        rw [he]; exact isOpen_univ
    · exact mem_iInter₂.mpr fun _ _ _ h => h
  choose g hg htest using bad
  have anchors (W : Set Z) : ∃ a : X, (f ⁻¹' W).Nonempty → f a ∈ W := by
    by_cases h : (f ⁻¹' W).Nonempty
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨Classical.arbitrary X,fun e => (h e).elim⟩
  choose a ha using anchors
  let E (t : Finset (X × Set Z)) (W : Set Z) : Set X :=
    if IsOpen W ∧ (g t ⁻¹' W).Nonempty then (g t ⁻¹' W)ᶜ else ∅
  have he (t : Finset (X × Set Z)) : #(⋃ W, E t W) ≤ κ := by
    apply smallMany hk hz
    intro W
    unfold E
    split
    · rename_i h
      exact (ho _).mp (h.1.preimage (g t).continuous) h.2
    · simp
  obtain ⟨S,hS,hcard,hclosed⟩ := smallHull hk (range fun W => (a W,W))
    (mk_range_le.trans hz) (fun t => (⋃ W, E t W) ×ˢ (Set.univ : Set (Set Z)))
    (fun t => smallProduct hk (he t) (by simpa using hz))
  let P := probe f S g
  have hj : @Joint X Z _ _ C(X,Z) P id := by
    letI : TopologicalSpace C(X,Z) := P
    apply continuous_def.mpr
    intro W hw
    apply isOpen_iff_forall_mem_open.mpr
    rintro ⟨q,x⟩ (hx : q x ∈ W)
    by_cases hq : q = f
    · subst q
      obtain ⟨c,hc,hfc,hxc⟩ : ∃ c : X, (c,W) ∈ S ∧ f c ∈ W ∧ ((x,W) ∈ S → x = c) := by
        by_cases h : (x,W) ∈ S
        · exact ⟨x,h,hx,fun _ => rfl⟩
        · exact ⟨a W,hS (mem_range_self W),ha W ⟨x,hx⟩,fun h' => (h h').elim⟩
      let L := f ⁻¹' W ∩ ({y | (y,W) ∈ S}ᶜ ∪ {c})
      have hsmall : #({y : X | (y,W) ∈ S}) ≤ κ :=
        (mk_le_mk_of_subset (show {y : X | (y,W) ∈ S} ⊆ Prod.fst '' S from
          fun y hy => ⟨(y,W),hy,rfl⟩)).trans (mk_image_le.trans hcard)
      have hl : IsOpen L := by
        apply (hw.preimage f.continuous).inter
        apply (ho _).mpr
        intro _
        rw [compl_union,compl_compl]
        exact (mk_le_mk_of_subset inter_subset_left).trans hsmall
      let B := {q : C(X,Z) | MapsTo q L W}
      have hxl : x ∈ L := ⟨hx, or_iff_not_imp_left.mpr fun h => hxc (not_not.mp h)⟩
      refine ⟨B ×ˢ L, fun z h => h.1 h.2, IsOpen.prod ?_ hl,
        fun _ h => h.1, hxl⟩
      intro _
      refine ⟨{(c,W)}, by simpa using hc, fun t ht htS y hy => ?_⟩
      have hx' := htest t (c,W) (ht (Finset.mem_singleton_self _)) hw hfc
      rcases hy.2 with hn' | heq
      · apply Classical.byContradiction
        intro hy'
        apply hn'
        apply hclosed t htS
        exact ⟨mem_iUnion.mpr ⟨W,by simpa [E,hw,show (g t ⁻¹' W).Nonempty from ⟨c,hx'⟩] using hy'⟩,trivial⟩
      · rw [show y = c from heq]; exact hx'
    · exact ⟨{q} ×ˢ (q ⁻¹' W), by rintro ⟨r,y⟩ ⟨hr,hy⟩; change r = q at hr; subst r; exact hy,
        IsOpen.prod (show IsOpen ({q} : Set C(X,Z)) from fun h => (hq (Eq.symm h)).elim)
          (hw.preimage q.continuous),rfl,hx⟩
  obtain ⟨t,ht,h⟩ := @hu C(X,Z) P id hj hf
  exact hg t (h t (by rfl) ht)

theorem deletion (hk : ℵ₀ ≤ κ)
    (ho : ∀ U : Set X, IsOpen U ↔ (U.Nonempty → #(Uᶜ : Set X) ≤ κ))
    {H : Set (Set X)} (hH : CompactFamily H) {W : Set X} (hw : W ∈ H) :
    {i : X | W \ {i} ∉ H}.Finite := by
  classical
  by_cases hne : W.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp hne] at hw ⊢
    simp [hw]
  have hW := (ho W).mp (hH.1 W hw) hne
  by_contra hinf
  let e := Set.Infinite.natEmbedding _ hinf
  let b : ℕ → X := fun n => (e n).val
  have hi : Function.Injective b := fun i j h => e.injective (Subtype.ext h)
  have hb (n : ℕ) : W \ {b n} ∉ H := (e n).property
  let D := Set.range b
  have hd : #D ≤ κ := (mk_le_aleph0_iff.mpr (countable_range b)).trans hk
  have hsub : D ⊆ W := by
    rintro _ ⟨n,rfl⟩
    by_contra h
    have hEq : W \ {b n} = W := by
      ext x
      exact ⟨fun hx => hx.1,fun hx => ⟨hx,fun he => h ((show x = b n from he) ▸ hx)⟩⟩
    exact hb n (hEq.symm ▸ hw)
  let V (n : ℕ) := W \ D ∪ {b n}
  have hv (n : ℕ) : IsOpen (V n) := by
    apply (ho _).mpr
    intro _
    apply le_trans _ (smallUnion hk hW hd)
    apply mk_le_mk_of_subset
    intro x hx
    exact or_iff_not_imp_left.mpr fun h => by
      apply Classical.byContradiction
      intro h'
      exact hx (Or.inl ⟨not_not.mp h,h'⟩)
  have he : ⋃₀ (Set.range V) = W := by
    ext x
    rw [sUnion_range,mem_iUnion]
    constructor
    · rintro ⟨n,h | h⟩
      · exact h.1
      · exact hsub ⟨n,Eq.symm h⟩
    · intro hx
      by_cases h : x ∈ D
      · obtain ⟨n,rfl⟩ := h; exact ⟨n,Or.inr rfl⟩
      · exact ⟨0,Or.inl ⟨hx,h⟩⟩
  obtain ⟨F,hF,hmem⟩ := hH.2.2 (range V) (by rintro _ ⟨n,rfl⟩; exact hv n) (he.symm ▸ hw)
  have hh (s : F) : ∃ n, V n = s.val := hF s.val s.property
  choose idx hidx using hh
  obtain ⟨n,hn⟩ := (Set.infinite_univ.diff (finite_range idx)).nonempty
  apply hb n
  apply hH.2.1 _ hmem
  · apply (ho _).mpr
    intro _
    change #((W ∩ {b n}ᶜ)ᶜ : Set X) ≤ κ
    rw [compl_inter,compl_compl]
    exact smallUnion hk hW ((mk_le_aleph0_iff.mpr (countable_singleton _)).trans hk)
  intro x hx
  obtain ⟨s,hs,hxs⟩ := mem_sUnion.mp hx
  let r : F := ⟨s,hs⟩
  have hm : x ∈ V (idx r) := by rw [hidx]; exact hxs
  rcases hm with h | h
  · exact ⟨h.1,fun heq => h.2 ⟨n,Eq.symm heq⟩⟩
  · have heq : x = b (idx r) := h
    exact ⟨hsub ⟨_,heq.symm⟩,fun h' => hn.2 ⟨r,hi (heq.symm.trans h')⟩⟩

theorem twice {A P : Type*} [TopologicalSpace A] [TopologicalSpace P]
    {F : P × A → A} {a : A} (hF : Continuous F)
    (hpair : Continuous (fun p : P => (p,F (p,a)))) :
    Continuous (F ∘ (fun p : P => (p,F (p,a)))) := by
  exact Continuous.comp hF hpair

theorem diagonal (a : X) {V : Set X} (hv : IsOpen V) :
    @IsOpen _ (splitTopology X X) {f : C(X,X) | f (f a) ∈ V} := by
  intro P _ g hg
  let F : P × X → X := fun p => g p.1 p.2
  have h : Continuous F := hg
  exact hv.preimage (twice (a := a) h
    (continuous_id.prodMk (h.comp (continuous_id.prodMk (continuous_const (y := a))))))

theorem lower (hk : ℵ₀ ≤ κ) (hx : κ < #X)
    (ho : ∀ U : Set X, IsOpen U ↔ (U.Nonempty → #(Uᶜ : Set X) ≤ κ))
    (a b : X) (hab : a ≠ b) : ¬ Concordant X X := by
  classical
  let g (i x : X) := if x = a then i else if x = i then b else x
  have cont (i : X) : Continuous (g i) := by
    apply continuous_def.mpr
    intro W hw
    apply (ho _).mpr
    rintro ⟨x,hx'⟩
    have hW := (ho _).mp hw ⟨g i x,hx'⟩
    apply le_trans _ (smallUnion hk hW (show #({a,i} : Set X) ≤ κ from
      (mk_le_aleph0_iff.mpr (by infer_instance)).trans hk))
    apply mk_le_mk_of_subset
    intro y hy
    by_cases ha : y = a
    · exact Or.inr (Or.inl ha)
    by_cases hi : y = i
    · exact Or.inr (Or.inr hi)
    exact Or.inl (by simpa [g,ha,hi] using hy)
  let G : X → C(X,X) := fun i => ⟨g i,cont i⟩
  let e := ContinuousMap.id X
  have approx (U : Set C(X,X)) (hu : @IsOpen _ (isTopology X X) U) :
      e ∈ U → #({i | G i ∉ U} : Set X) ≤ κ := by
    change GenerateOpen (isSubbase X X) U at hu
    induction hu with
    | basic s hs =>
      obtain ⟨H,W,hH,hw,rfl⟩ := hs
      intro h
      change W ∈ H at h
      by_cases hw' : W.Nonempty
      swap
      · rw [not_nonempty_iff_eq_empty.mp hw'] at h ⊢
        simp [isTest,h]
      have hd := deletion hk ho hH h
      apply le_trans _ (smallUnion hk ((ho W).mp hw hw')
        ((mk_le_aleph0_iff.mpr hd.countable).trans hk))
      apply mk_le_mk_of_subset
      intro i hi
      by_contra hbad
      have hiw : i ∈ W := by simpa using (not_or.mp hbad).1
      have hh : W \ {i} ∈ H := by simpa using (not_or.mp hbad).2
      apply hi
      apply hH.2.1 _ hh _ (hw.preimage (G i).continuous)
      rintro x ⟨hxw,hxi⟩
      change g i x ∈ W
      by_cases hxa : x = a
      · simpa [g,hxa] using hiw
      · simpa [g,hxa,show x ≠ i from hxi] using hxw
    | univ => simp
    | inter s t _ _ hs ht =>
      intro h
      apply le_trans _ (smallUnion hk (hs h.1) (ht h.2))
      exact mk_le_mk_of_subset fun i hi => not_and_or.mp hi
    | sUnion S _ ih =>
      intro h
      obtain ⟨s,hs,he⟩ := mem_sUnion.mp h
      apply le_trans _ (ih _ hs he)
      exact mk_le_mk_of_subset fun i hi h' => hi (mem_sUnion.mpr ⟨s,hs,h'⟩)
  intro heq
  have hv : IsOpen ({b}ᶜ : Set X) := (ho _).mpr fun _ => by
    rw [compl_compl]
    exact (mk_le_aleph0_iff.mpr (countable_singleton _)).trans hk
  have hd := diagonal a hv
  rw [← show isTopology X X = splitTopology X X from heq] at hd
  have h := approx _ hd hab
  have hb := smallUnion hk h ((mk_le_aleph0_iff.mpr (countable_singleton a)).trans hk)
  apply not_le.mpr hx
  rw [← mk_univ]
  apply le_trans _ hb
  apply mk_le_mk_of_subset
  intro i _
  by_cases hi : i = a
  · exact Or.inr hi
  · left
    change ¬ g i (g i a) ∈ ({b}ᶜ : Set X)
    simp [g,hi]

/-- One domain simultaneously defeats any set-indexed collection of targets. -/
theorem familyCounterexample (Y : I → Type u) [∀ i, TopologicalSpace (Y i)] :
    ∃ (A : Type u) (_ : TopologicalSpace A),
      (∀ i, coTopology A (Y i) = isTopology A (Y i) ∧ Concordant A (Y i)) ∧
      ¬ Concordant A A := by
  let k : Cardinal.{u} := max ℵ₀ #(Σ i, Set (Y i))
  have hk : ℵ₀ ≤ k := le_max_left _ _
  let A := Set k.out
  have hi : Infinite k.out := aleph0_le_mk_iff.mp (by rw [mk_out]; exact hk)
  have hx : k < #A := by
    unfold A
    rw [mk_set,mk_out]
    exact cantor k
  letI : TopologicalSpace A := sparse A k hk
  have ho : ∀ U : Set A, IsOpen U ↔ (U.Nonempty → #(Uᶜ : Set A) ≤ k) := fun _ => Iff.rfl
  refine ⟨A, inferInstance, ?_, lower hk hx ho ∅ Set.univ (Ne.symm Set.univ_nonempty.ne_empty)⟩
  intro i
  have hz : #(Set (Y i)) ≤ k := by
    let e : Set (Y i) → (Σ j, Set (Y j)) := fun U => ⟨i,U⟩
    have hinj : Function.Injective e := by
      intro a b h
      simpa [e] using h
    rw [← mk_range_eq e hinj]
    exact (mk_set_le (range e)).trans (le_max_right _ _)
  have h1 : splitTopology A (Y i) ≤ isTopology A (Y i) := split_finest _ isbell_splitting
  have h2 : isTopology A (Y i) ≤ coTopology A (Y i) := is_finer_co
  have h3 : coTopology A (Y i) ≤ splitTopology A (Y i) := upper hk hz ho
  exact ⟨le_antisymm (h3.trans h1) h2, le_antisymm (h2.trans h3) h1⟩

theorem counterexample (Y : Type u) [TopologicalSpace Y] :
    ∃ (A : Type u) (_ : TopologicalSpace A),
      coTopology A Y = isTopology A Y ∧ Concordant A Y ∧ ¬ Concordant A A := by
  obtain ⟨A,t,h,hn⟩ := familyCounterexample (fun _ : PUnit.{u+1} => Y)
  exact ⟨A,t,(h PUnit.unit).1,(h PUnit.unit).2,hn⟩

theorem retractObstruction (Y : Type u) [TopologicalSpace Y] :
    ∃ (A : Type u) (_ : TopologicalSpace A), Concordant A Y ∧
      ∀ (B : Type u) [TopologicalSpace B] (i : C(A,B)) (r : C(B,A)),
        Function.LeftInverse r i → ¬ Concordant A B := by
  obtain ⟨A,t,_,h,hn⟩ := counterexample Y
  exact ⟨A,t,h,fun _ _ i r hri => nonconcordance_extension i r hri hn⟩

theorem P68_negative :
    ¬ ∃ (Y : Type u) (_ : TopologicalSpace Y),
      ∀ (A : Type u) [TopologicalSpace A], Concordant A Y →
        ∀ (B : Type u) [TopologicalSpace B], Concordant A B := by
  rintro ⟨Y,t,h⟩
  obtain ⟨A,s,_,ha,hb⟩ := counterexample Y
  exact hb (h A ha A)

def HarmonicFor (A Y : Type u) [TopologicalSpace A] [TopologicalSpace Y] : Prop :=
  coTopology A Y = isTopology A Y ∧ Concordant A Y

theorem noUniversalHarmonicDetector :
    ¬ ∃ (Y : Type u) (_ : TopologicalSpace Y),
      ∀ (A : Type u) [TopologicalSpace A], HarmonicFor A Y →
        ∀ (B : Type u) [TopologicalSpace B], HarmonicFor A B := by
  rintro ⟨Y,t,h⟩
  obtain ⟨A,s,hc,ha,hb⟩ := counterexample Y
  exact hb (h A ⟨hc,ha⟩ A).2

#print axioms familyCounterexample
#print axioms retractObstruction
#print axioms noUniversalHarmonicDetector
#print axioms smallHull
#print axioms upper
#print axioms deletion
#print axioms twice
#print axioms diagonal
#print axioms lower
#print axioms counterexample
#print axioms P68_negative
end
end P68
