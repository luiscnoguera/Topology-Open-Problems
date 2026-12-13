import TraceInterior

open Set Topology TopologicalSpace FunctionCertificates P76DirectObservation P76TraceInterior

namespace P76TraceCounterexample
set_option autoImplicit false
set_option warningAsError true

universe u
variable {B : Type u} [TopologicalSpace B]

/-- A compact-covering section of a consonant base detects every clopen mask,
even if the domain has more opens than the base. -/
theorem section_clopen_tests {Y : Type u} [TopologicalSpace Y]
    (q : Y → B) (s : B → Y) (hq : Continuous q) (hs : Continuous s)
    (hqs : Function.RightInverse s q) (hB : Consonant B)
    (hm : ∀ C : Set Y, IsOpen C → IsClosed C →
      ∃ V : Set B, IsOpen V ∧ C = q ⁻¹' V) :
    ConstantClopenTests Y := by
  classical
  intro H hH U hU
  let M : Set (Set B) := {V | IsOpen V ∧ U ∩ q ⁻¹' V ∈ H}
  have hM : CompactFamily M := by
    refine ⟨fun V hV => hV.1,?_,?_⟩
    · intro V hV W hW hVW
      exact ⟨hW,hH.2.1 _ hV.2 _ ((hH.1 U hU).inter (hW.preimage hq))
        (fun x hx => ⟨hx.1,hVW hx.2⟩)⟩
    · intro C hC hmem
      let D : Set (Set Y) := (fun V : Set B => U ∩ q ⁻¹' V) '' C
      have hD : ∀ O ∈ D, IsOpen O := by
        rintro O ⟨V,hV,rfl⟩
        exact (hH.1 U hU).inter ((hC V hV).preimage hq)
      have he : ⋃₀ D = U ∩ q ⁻¹' ⋃₀ C := by
        ext x
        constructor
        · rintro ⟨O,⟨V,hV,rfl⟩,hx⟩
          exact ⟨hx.1,mem_sUnion.mpr ⟨V,hV,hx.2⟩⟩
        · intro hx
          obtain ⟨V,hV,hxV⟩ := mem_sUnion.mp hx.2
          exact mem_sUnion.mpr ⟨U ∩ q ⁻¹' V,⟨V,hV,rfl⟩,hx.1,hxV⟩
      obtain ⟨F,hF,hFH⟩ := hH.2.2 D hD (he.symm ▸ hmem.2)
      have hrep (O : F) : ∃ V ∈ C, U ∩ q ⁻¹' V = O.val := hF O.val O.property
      choose r hr hre using hrep
      let T : Finset (Set B) := F.attach.image r
      have hTC (V : Set B) (hV : V ∈ T) : V ∈ C := by
        obtain ⟨O,_,rfl⟩ := Finset.mem_image.mp hV
        exact hr O
      have hTo : IsOpen (⋃₀ (↑T : Set (Set B))) :=
        isOpen_sUnion (fun V hV => hC V (hTC V hV))
      refine ⟨T,hTC,hTo,?_⟩
      apply hH.2.1 _ hFH _ ((hH.1 U hU).inter (hTo.preimage hq))
      intro x hx
      obtain ⟨O,hO,hxO⟩ := mem_sUnion.mp hx
      let o : F := ⟨O,hO⟩
      have hxr : x ∈ U ∩ q ⁻¹' r o := by rw [hre o]; exact hxO
      exact ⟨hxr.1,mem_sUnion.mpr ⟨r o,Finset.mem_image.mpr
        ⟨o,Finset.mem_attach _ _,rfl⟩,hxr.2⟩⟩
  have htop : (univ : Set B) ∈ M := ⟨isOpen_univ,by simpa using hU⟩
  obtain ⟨L,hL,_,hgen⟩ := hB M hM univ htop
  refine ⟨s '' L,hL.image hs,?_⟩
  intro C hCo hCc hAC
  obtain ⟨V,hVo,he⟩ := hm C hCo hCc
  have hLV : L ⊆ V := by
    intro b hb
    have h : s b ∈ C := hAC ⟨b,hb,rfl⟩
    rw [he] at h
    change q (s b) ∈ V at h
    rwa [hqs b] at h
  rw [he]
  exact (hgen V hVo hLV).2

/-- All finite spaces are consonant, regardless of separation. -/
theorem finite_consonant {Y : Type u} [TopologicalSpace Y] [Finite Y] :
    Consonant Y := by
  intro H hH U hU
  exact ⟨U,(Set.toFinite U).isCompact,subset_rfl,
    fun G hG hUG => hH.2.1 U hU G hG hUG⟩

/-- Base topology: countable omissions at one distinguished point. -/
def Prime (E : Type u) (_p : E) := E

instance primeTopology (E : Type u) (p : E) : TopologicalSpace (Prime E p) where
  IsOpen U := (show Prime E p from p) ∈ U → Uᶜ.Countable
  isOpen_univ := by simp
  isOpen_inter U V hU hV hp := by
    rw [compl_inter]
    exact (hU hp.1).union (hV hp.2)
  isOpen_sUnion C hC hp := by
    obtain ⟨U,hU,hpU⟩ := mem_sUnion.mp hp
    exact (hC U hU hpU).mono (fun x hx hxu => hx (mem_sUnion.mpr ⟨U,hU,hxu⟩))

theorem prime_open {E : Type u} (p : E) (U : Set (Prime E p)) :
    IsOpen U ↔ ((show Prime E p from p) ∈ U → Uᶜ.Countable) := Iff.rfl

theorem prime_compact_finite {E : Type u} (p : E) (K : Set (Prime E p))
    (hK : IsCompact K) : K.Finite := by
  classical
  by_contra hn
  let e := (show K.Infinite from hn).natEmbedding K
  let f : ℕ → Prime E p := fun n => (e n).val
  have hf : Function.Injective f := fun _ _ h => e.injective (Subtype.ext h)
  let S := range f
  have hSK : S ⊆ K := by
    rintro x ⟨n,rfl⟩
    exact (e n).property
  have hSc : S.Countable := countable_range f
  have hSi : S.Infinite := infinite_range_of_injective hf
  let T := S \ {(show Prime E p from p)}
  have hTc : T.Countable := hSc.mono diff_subset
  have hpT : (show Prime E p from p) ∉ T := by simp [T]
  have hTi : T.Infinite := by
    intro hf
    apply hSi
    apply (hf.union (finite_singleton (show Prime E p from p))).subset
    intro x hx
    by_cases he : x = p
    · exact Or.inr (mem_singleton_iff.mpr he)
    · exact Or.inl ⟨hx,he⟩
  have hTcl : IsClosed T := isOpen_compl_iff.mp
    ((prime_open p Tᶜ).mpr (fun _ => by simpa using hTc))
  have hKT : IsCompact T := by
    have he : K ∩ T = T := inter_eq_right.mpr (diff_subset.trans hSK)
    rw [← he]
    exact hK.inter_right hTcl
  have hsOpen (x : T) : IsOpen ({x.val} : Set (Prime E p)) :=
    (prime_open p _).mpr (fun hp => (hpT ((mem_singleton_iff.mp hp).symm ▸ x.property)).elim)
  have hcov : T ⊆ ⋃ x : T, ({x.val} : Set (Prime E p)) := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,mem_singleton x⟩
  obtain ⟨F,hF⟩ := hKT.elim_finite_subcover (fun x : T => {x.val}) hsOpen hcov
  apply hTi
  apply (F.finite_toSet.image Subtype.val).subset
  intro x hx
  obtain ⟨y,hy⟩ := mem_iUnion.mp (hF hx)
  obtain ⟨hyF,hxy⟩ := mem_iUnion.mp hy
  exact ⟨y,hyF,(mem_singleton_iff.mp hxy).symm⟩

/-- The co-countable prime base is consonant. Countable diagonalization,
not local compactness, produces the finite generator. -/
theorem prime_consonant {E : Type u} (p : E) : Consonant (Prime E p) := by
  classical
  let b : Prime E p := p
  intro H hH U hU
  by_cases hbU : b ∈ U
  · by_contra hn
    have hbad (K : Set (Prime E p)) (hK : K.Finite) (hKU : K ⊆ U) :
        ∃ G : Set (Prime E p), IsOpen G ∧ K ⊆ G ∧ G ∉ H := by
      by_contra h
      apply hn
      refine ⟨K,hK.isCompact,hKU,?_⟩
      intro G hG hKG
      by_contra hGH
      exact h ⟨G,hG,hKG,hGH⟩
    let S := U \ {b}
    have hex (F : Set (Prime E p)) :
        ∃ O : Set (Prime E p), (F.Finite ∧ F ⊆ S) →
          IsOpen O ∧ b ∈ O ∧ F ⊆ O ∧ O ⊆ U ∧ O ∉ H := by
      by_cases hf : F.Finite ∧ F ⊆ S
      · have hsub : insert b F ⊆ U := by
          intro x hx
          rcases Set.mem_insert_iff.mp hx with he | hx
          · rw [he]
            exact hbU
          · exact (hf.2 hx).1
        obtain ⟨G,hGo,hKG,hGH⟩ := hbad (insert b F) (hf.1.insert b) hsub
        refine ⟨G ∩ U,fun _ => ⟨hGo.inter (hH.1 U hU),?_,?_,inter_subset_right,?_⟩⟩
        · exact ⟨hKG (Set.mem_insert _ _),hbU⟩
        · intro x hx
          exact ⟨hKG (Set.mem_insert_of_mem _ hx),(hf.2 hx).1⟩
        · intro h
          exact hGH (hH.2.1 _ h _ hGo inter_subset_left)
      · exact ⟨U,fun h => (hf h).elim⟩
    choose O hO using hex
    let step : Set (Prime E p) → Set (Prime E p) := fun R =>
      R ∪ ⋃ F ∈ {F : Set (Prime E p) | F.Finite ∧ F ⊆ R}, U \ O F
    let R : ℕ → Set (Prime E p) := fun n => Nat.rec ∅ (fun _ T => step T) n
    have hr0 : R 0 = ∅ := rfl
    have hrs (n : ℕ) : R (n+1) = step (R n) := rfl
    have hmono : Monotone R := monotone_nat_of_le_succ (fun n => by
      rw [hrs]; exact subset_union_left)
    have hR (n : ℕ) : (R n).Countable ∧ R n ⊆ S := by
      induction n with
      | zero => simp [hr0]
      | succ n ih =>
        rw [hrs]
        change (R n ∪ ⋃ F ∈ {F : Set (Prime E p) | F.Finite ∧ F ⊆ R n}, U \ O F).Countable ∧
          R n ∪ ⋃ F ∈ {F : Set (Prime E p) | F.Finite ∧ F ⊆ R n}, U \ O F ⊆ S
        have hfc := Set.countable_setOf_finite_subset ih.1
        constructor
        · apply ih.1.union
          apply hfc.biUnion
          intro F hF
          have ho := hO F ⟨hF.1,hF.2.trans ih.2⟩
          exact ((prime_open p _).mp ho.1 ho.2.1).mono (fun x hx => hx.2)
        · apply union_subset ih.2
          intro x hx
          obtain ⟨F,hxF⟩ := mem_iUnion.mp hx
          obtain ⟨hF,hxO⟩ := mem_iUnion.mp hxF
          have ho := hO F ⟨hF.1,hF.2.trans ih.2⟩
          exact ⟨hxO.1,fun he => hxO.2 ((mem_singleton_iff.mp he).symm ▸ ho.2.1)⟩
    let T := ⋃ n, R n
    have hTc : T.Countable := Set.countable_iUnion (fun n => (hR n).1)
    have hTS : T ⊆ S := iUnion_subset (fun n => (hR n).2)
    let V := U \ T
    have hbV : b ∈ V := ⟨hbU,fun h => (hTS h).2 (mem_singleton b)⟩
    have hVo : IsOpen V := (prime_open p _).mpr (fun _ => by
      apply (((prime_open p U).mp (hH.1 U hU) hbU).union hTc).mono
      intro x hx
      by_cases hxU : x ∈ U
      · exact Or.inr (by_contra (fun h => hx ⟨hxU,h⟩))
      · exact Or.inl hxU)
    have hstage (F : Set (Prime E p)) (hF : F.Finite) (hFT : F ⊆ T) :
        ∃ n, F ⊆ R n := by
      have hchoose (x : F) : ∃ n, x.val ∈ R n := mem_iUnion.mp (hFT x.property)
      choose r hr using hchoose
      let n := hF.toFinset.attach.sup (fun x => r ⟨x.val,hF.mem_toFinset.mp x.property⟩)
      refine ⟨n,?_⟩
      intro x hx
      let a : hF.toFinset := ⟨x,hF.mem_toFinset.mpr hx⟩
      have ha : r ⟨a.val,hF.mem_toFinset.mp a.property⟩ ≤ n :=
        Finset.le_sup (f := fun x : hF.toFinset => r ⟨x.val,hF.mem_toFinset.mp x.property⟩)
          (Finset.mem_attach _ a)
      exact hmono ha (hr ⟨x,hx⟩)
    have hnot (F : Set (Prime E p)) (hF : F.Finite) (hFT : F ⊆ T) :
        V ∪ F ∉ H := by
      have ho := hO F ⟨hF,hFT.trans hTS⟩
      obtain ⟨n,hnF⟩ := hstage F hF hFT
      have hmiss : U \ O F ⊆ T := by
        intro x hx
        apply mem_iUnion.mpr
        refine ⟨n+1,?_⟩
        rw [hrs]
        exact Or.inr (mem_iUnion.mpr ⟨F,mem_iUnion.mpr ⟨⟨hF,hnF⟩,hx⟩⟩)
      have hsub : V ∪ F ⊆ O F := by
        intro x hx
        rcases hx with hx | hx
        · by_cases h : x ∈ O F
          · exact h
          · exact False.elim (hx.2 (hmiss ⟨hx.1,h⟩))
        · exact ho.2.2.1 hx
      intro h
      exact ho.2.2.2.2 (hH.2.1 _ h _ ho.1 hsub)
    let C : Set (Set (Prime E p)) := {G | ∃ F : Set (Prime E p), F.Finite ∧ F ⊆ T ∧ G = V ∪ F}
    have hCo (G : Set (Prime E p)) (hG : G ∈ C) : IsOpen G := by
      obtain ⟨F,_,hFT,rfl⟩ := hG
      exact hVo.union ((prime_open p F).mpr (fun h => ((hTS (hFT h)).2 (mem_singleton b)).elim))
    have he : ⋃₀ C = U := by
      ext x
      constructor
      · rintro ⟨G,⟨F,_,hFT,rfl⟩,hx⟩
        exact hx.elim (fun h => h.1) (fun h => (hTS (hFT h)).1)
      · intro hx
        by_cases hxT : x ∈ T
        · exact mem_sUnion.mpr ⟨V ∪ {x},⟨{x},finite_singleton _,singleton_subset_iff.mpr hxT,rfl⟩,Or.inr (mem_singleton _)⟩
        · exact mem_sUnion.mpr ⟨V ∪ ∅,⟨∅,finite_empty,empty_subset _,rfl⟩,Or.inl ⟨hx,hxT⟩⟩
    obtain ⟨F,hFC,hFH⟩ := hH.2.2 C hCo (he.symm ▸ hU)
    have hp (G : F) : ∃ A : Set (Prime E p), A.Finite ∧ A ⊆ T ∧ G.val = V ∪ A :=
      hFC G.val G.property
    choose a ha hAT haeq using hp
    let A := ⋃ G : F, a G
    have hA : A.Finite := Set.finite_iUnion (fun G : F => ha G)
    have hAT' : A ⊆ T := iUnion_subset hAT
    have hsub : ⋃₀ (↑F : Set (Set (Prime E p))) ⊆ V ∪ A := by
      intro x hx
      obtain ⟨G,hGF,hxG⟩ := mem_sUnion.mp hx
      let g : F := ⟨G,hGF⟩
      have hxa : x ∈ V ∪ a g := by rw [← haeq g]; exact hxG
      exact hxa.elim Or.inl (fun h => Or.inr (mem_iUnion.mpr ⟨g,h⟩))
    have hVAo : IsOpen (V ∪ A) :=
      hVo.union ((prime_open p A).mpr (fun h => ((hTS (hAT' h)).2 (mem_singleton b)).elim))
    exact hnot A hA hAT' (hH.2.1 _ hFH _ hVAo hsub)
  · let C : Set (Set (Prime E p)) := {G | ∃ x ∈ U, G = {x}}
    have hCo (G : Set (Prime E p)) (hG : G ∈ C) : IsOpen G := by
      obtain ⟨x,hx,rfl⟩ := hG
      apply (prime_open p _).mpr
      intro h
      have he : b = x := mem_singleton_iff.mp h
      exact (hbU (by rw [he]; exact hx)).elim
    have he : ⋃₀ C = U := by
      ext x
      constructor
      · rintro ⟨G,⟨y,hy,rfl⟩,hx⟩
        exact (mem_singleton_iff.mp hx).symm ▸ hy
      · intro hx
        exact mem_sUnion.mpr ⟨{x},⟨x,hx,rfl⟩,mem_singleton x⟩
    obtain ⟨F,hF,hFH⟩ := hH.2.2 C hCo (he.symm ▸ hU)
    have hfin : (⋃₀ (↑F : Set (Set (Prime E p)))).Finite := by
      apply F.finite_toSet.sUnion
      intro G hG
      obtain ⟨x,_,rfl⟩ := hF G hG
      exact finite_singleton _
    refine ⟨⋃₀ (↑F : Set (Set (Prime E p))),hfin.isCompact,?_,?_⟩
    · rw [← he]
      exact sUnion_mono hF
    · intro G hG hsub
      exact hH.2.1 _ hFH G hG hsub


abbrev Labels (I : Type u) := Prime (Option (ℕ × I)) none

def infinity {I : Type u} : Labels I := none

def tagged {I : Type u} (n : ℕ) (i : I) : Labels I := some (n,i)

def block (I : Type u) (n : ℕ) : Set (Labels I) := range (tagged n)

def row {I : Type u} (x : Labels I) : ℕ :=
  match (show Option (ℕ × I) from x) with
  | none => 0
  | some a => a.1

theorem infinity_not_block {I : Type u} (n : ℕ) :
    (infinity : Labels I) ∉ block I n := by
  rintro ⟨i,hi⟩
  change some (n,i) = none at hi
  exact Option.noConfusion hi

theorem row_block {I : Type u} {n : ℕ} {b : Labels I} (hb : b ∈ block I n) :
    row b = n := by
  obtain ⟨i,rfl⟩ := hb
  rfl

theorem block_not_countable (I : Type u) [Uncountable I] (n : ℕ) :
    ¬ (block I n).Countable := by
  intro h
  apply Set.not_countable_univ (α := I)
  have hi : Function.Injective (tagged (I := I) n) := by
    intro a b hab
    exact congrArg Prod.snd (Option.some.inj hab)
  have he : (tagged (I := I) n) ⁻¹' block I n = (univ : Set I) :=
    eq_univ_of_forall (fun i => ⟨i,rfl⟩)
  rw [← he]
  exact h.preimage hi

/-- Upper topology: at infinity only finitely many blocks may be missed
beyond a countable exceptional set. -/
def FineOpen {I : Type u} (W : Set (Labels I)) : Prop :=
  infinity ∈ W → ∃ F : Finset ℕ, ∃ C : Set (Labels I), C.Countable ∧
    ∀ n ∉ F, block I n ⊆ W ∪ C

theorem fine_univ {I : Type u} : FineOpen (univ : Set (Labels I)) := by
  intro _
  exact ⟨∅,∅,countable_empty,fun _ _ => by simp⟩

theorem fine_inter {I : Type u} {V W : Set (Labels I)}
    (hV : FineOpen V) (hW : FineOpen W) : FineOpen (V ∩ W) := by
  classical
  intro hp
  obtain ⟨F,C,hC,hFV⟩ := hV hp.1
  obtain ⟨G,D,hD,hGW⟩ := hW hp.2
  refine ⟨F ∪ G,C ∪ D,hC.union hD,?_⟩
  intro n hn x hx
  have hf : n ∉ F := fun h => hn (Finset.mem_union.mpr (Or.inl h))
  have hg : n ∉ G := fun h => hn (Finset.mem_union.mpr (Or.inr h))
  rcases hFV n hf hx with hv | hc
  · rcases hGW n hg hx with hw | hd
    · exact Or.inl ⟨hv,hw⟩
    · exact Or.inr (Or.inr hd)
  · exact Or.inr (Or.inl hc)

theorem base_fine {I : Type u} {V : Set (Labels I)} (hV : IsOpen V) :
    FineOpen V := by
  intro hp
  refine ⟨∅,Vᶜ,(prime_open none V).mp hV hp,?_⟩
  intro n _ x _
  by_cases hx : x ∈ V
  · exact Or.inl hx
  · exact Or.inr hx

/-- The two layers have the same label, but a lower open membership
forces upper open membership. -/
def Layer (I : Type u) := Labels I × Bool

def low {I : Type u} (b : Labels I) : Layer I := (b,false)
def high {I : Type u} (b : Labels I) : Layer I := (b,true)
def label {I : Type u} (y : Layer I) : Labels I := y.1

instance layerTopology (I : Type u) : TopologicalSpace (Layer I) where
  IsOpen O := IsOpen (low ⁻¹' O) ∧ FineOpen (high ⁻¹' O) ∧
    low ⁻¹' O ⊆ high ⁻¹' O
  isOpen_univ := ⟨isOpen_univ,fine_univ,subset_rfl⟩
  isOpen_inter V W hV hW :=
    ⟨hV.1.inter hW.1,fine_inter hV.2.1 hW.2.1,
      fun x hx => ⟨hV.2.2 hx.1,hW.2.2 hx.2⟩⟩
  isOpen_sUnion C hC := by
    refine ⟨?_,?_,?_⟩
    · have he : low ⁻¹' ⋃₀ C = ⋃ V : C, low ⁻¹' V.val := by
        ext x
        constructor
        · intro hx
          obtain ⟨V,hV,hxV⟩ := mem_sUnion.mp hx
          exact mem_iUnion.mpr ⟨⟨V,hV⟩,hxV⟩
        · intro hx
          obtain ⟨V,hxV⟩ := mem_iUnion.mp hx
          exact mem_sUnion.mpr ⟨V.val,V.property,hxV⟩
      rw [he]
      exact isOpen_iUnion (fun V : C => (hC V.val V.property).1)
    · intro hp
      obtain ⟨V,hV,hpV⟩ := mem_sUnion.mp hp
      obtain ⟨F,D,hD,hF⟩ := (hC V hV).2.1 hpV
      refine ⟨F,D,hD,?_⟩
      intro n hn x hx
      rcases hF n hn hx with hxV | hxD
      · exact Or.inl (mem_sUnion.mpr ⟨V,hV,hxV⟩)
      · exact Or.inr hxD
    · intro x hx
      obtain ⟨V,hV,hxV⟩ := mem_sUnion.mp hx
      exact mem_sUnion.mpr ⟨V,hV,(hC V hV).2.2 hxV⟩

theorem label_low {I : Type u} : Function.RightInverse (@low I) label := fun _ => rfl

theorem low_cont {I : Type u} : Continuous (@low I) :=
  continuous_def.mpr (fun _ h => h.1)

theorem label_cont {I : Type u} : Continuous (@label I) := by
  apply continuous_def.mpr
  intro V hV
  exact ⟨hV,base_fine hV,subset_rfl⟩

theorem layer_clopen {I : Type u} (C : Set (Layer I)) (hCo : IsOpen C)
    (hCc : IsClosed C) : ∃ V : Set (Labels I), IsOpen V ∧ C = label ⁻¹' V := by
  let V := low ⁻¹' C
  refine ⟨V,hCo.1,?_⟩
  have hrev : high ⁻¹' C ⊆ low ⁻¹' C := by
    intro b hb
    by_contra hn
    exact ((hCc.isOpen_compl).2.2 hn) hb
  ext y
  rcases y with ⟨b,i⟩
  cases i
  · rfl
  · exact ⟨fun h => hrev h,fun h => hCo.2.2 h⟩

theorem layer_mask_tests (I : Type u) : ConstantClopenTests (Layer I) :=
  section_clopen_tests label low label_cont low_cont label_low
    (prime_consonant (none : Option (ℕ × I))) layer_clopen

/-- Clopen separation from a finite set of labels, even at infinity. -/
theorem finite_label_separation {I : Type u} (L : Set (Labels I)) (hL : L.Finite)
    (b : Labels I) (hb : b ∉ L) :
    ∃ V : Set (Labels I), IsOpen V ∧ IsClosed V ∧ L ⊆ V ∧ b ∉ V := by
  by_cases hp : b = infinity
  · refine ⟨L,?_,?_,subset_rfl,hb⟩
    · exact (prime_open none L).mpr (fun h => (hb (hp.symm ▸ h)).elim)
    · apply isOpen_compl_iff.mp
      exact (prime_open none Lᶜ).mpr (fun _ => by simpa using hL.countable)
  · refine ⟨{b}ᶜ,?_,?_,?_,by simp⟩
    · exact (prime_open none _).mpr (fun _ => by simp)
    · apply isOpen_compl_iff.mp
      rw [compl_compl]
      exact (prime_open none _).mpr (fun h => (hp (mem_singleton_iff.mp h).symm).elim)
    · intro x hx he
      exact hb ((mem_singleton_iff.mp he) ▸ hx)

theorem label_image_finite {I : Type u} (A : Set (Layer I)) (hA : IsCompact A) :
    (label '' A).Finite :=
  prime_compact_finite (none : Option (ℕ × I)) _ (hA.image label_cont)

theorem finite_label_preimage {I : Type u} (L : Set (Labels I)) (hL : L.Finite) :
    (label ⁻¹' L : Set (Layer I)).Finite := by
  have he : (label ⁻¹' L : Set (Layer I)) = low '' L ∪ high '' L := by
    ext y
    rcases y with ⟨b,i⟩
    cases i
    · constructor
      · intro h
        exact Or.inl ⟨b,h,rfl⟩
      · rintro (⟨x,hx,hxy⟩ | ⟨x,hx,hxy⟩)
        all_goals
          change b ∈ L
          have hxb : x = b := congrArg label hxy
          rw [← hxb]
          exact hx
    · constructor
      · intro h
        exact Or.inr ⟨b,h,rfl⟩
      · rintro (⟨x,hx,hxy⟩ | ⟨x,hx,hxy⟩)
        all_goals
          change b ∈ L
          have hxb : x = b := congrArg label hxy
          rw [← hxb]
          exact hx
  rw [he]
  exact (hL.image low).union (hL.image high)

theorem hull_finite {I : Type u} (A : Set (Layer I)) (hA : IsCompact A) :
    (Hull A).Finite := by
  apply (finite_label_preimage (label '' A) (label_image_finite A hA)).subset
  intro y hy
  by_contra hn
  obtain ⟨V,hVo,hVc,hsub,hbad⟩ :=
    finite_label_separation (label '' A) (label_image_finite A hA) (label y) hn
  have hm : Mask A (label ⁻¹' V) :=
    ⟨hVo.preimage label_cont,hVc.preimage label_cont,
      fun x hx => hsub ⟨x,hx,rfl⟩⟩
  exact hbad (hy _ hm)

theorem layer_traces (I : Type u) : TraceConsonant (Layer I) := by
  intro A hA
  letI : Finite (Hull A) := (hull_finite A hA).to_subtype
  exact finite_consonant

def upper (I : Type u) : Set (Layer I) := range high

def Good (I : Type u) : Set (Set (Layer I)) :=
  {O | IsOpen O ∧ high infinity ∈ O ∧
    ∀ n : ℕ, ∃ b ∈ block I n, high b ∈ O}

theorem upper_open (I : Type u) : IsOpen (upper I) := by
  have hlow : low ⁻¹' upper I = ∅ := by
    ext b
    constructor
    · rintro ⟨a,he⟩
      cases he
    · simp
  have hhigh : high ⁻¹' upper I = univ := eq_univ_of_forall (fun b => ⟨b,rfl⟩)
  exact ⟨by rw [hlow]; exact isOpen_empty,by rw [hhigh]; exact fine_univ,
    by rw [hlow]; exact empty_subset _⟩

theorem good_compact (I : Type u) [Uncountable I] : CompactFamily (Good I) := by
  classical
  refine ⟨fun O h => h.1,?_,?_⟩
  · intro O hO V hV hOV
    exact ⟨hV,hOV hO.2.1,fun n => by
      obtain ⟨b,hb,hbo⟩ := hO.2.2 n
      exact ⟨b,hb,hOV hbo⟩⟩
  · intro C hC hUC
    obtain ⟨O,hOC,hpO⟩ := mem_sUnion.mp hUC.2.1
    obtain ⟨F,D,hD,hFD⟩ := (hC O hOC).2.1 hpO
    have hex (n : F) : ∃ V ∈ C, ∃ b ∈ block I n.val, high b ∈ V := by
      obtain ⟨b,hb,hbu⟩ := hUC.2.2 n.val
      obtain ⟨V,hVC,hbV⟩ := mem_sUnion.mp hbu
      exact ⟨V,hVC,b,hb,hbV⟩
    choose V hVC hV using hex
    let G : Finset (Set (Layer I)) := insert O (F.attach.image V)
    have hGC (T : Set (Layer I)) (hT : T ∈ G) : T ∈ C := by
      rcases Finset.mem_insert.mp hT with rfl | hT
      · exact hOC
      · obtain ⟨n,_,rfl⟩ := Finset.mem_image.mp hT
        exact hVC n
    refine ⟨G,hGC,isOpen_sUnion (fun T hT => hC T (hGC T hT)),?_,?_⟩
    · exact mem_sUnion.mpr ⟨O,Finset.mem_insert_self _ _,hpO⟩
    · intro n
      by_cases hn : n ∈ F
      · let k : F := ⟨n,hn⟩
        obtain ⟨b,hb,hbV⟩ := hV k
        exact ⟨b,hb,mem_sUnion.mpr ⟨V k,Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨k,Finset.mem_attach _ _,rfl⟩),hbV⟩⟩
      · have hex' : ∃ b ∈ block I n, b ∉ D := by
          by_contra h
          apply block_not_countable I n
          apply hD.mono
          intro b hb
          by_contra hbd
          exact h ⟨b,hb,hbd⟩
        obtain ⟨b,hb,hbd⟩ := hex'
        rcases hFD n hn hb with hbo | hbad
        · exact ⟨b,hb,mem_sUnion.mpr ⟨O,Finset.mem_insert_self _ _,hbo⟩⟩
        · exact (hbd hbad).elim

theorem upper_good (I : Type u) [Uncountable I] : upper I ∈ Good I := by
  haveI : Nonempty I := inferInstance
  let i : I := Classical.choice (inferInstance : Nonempty I)
  exact ⟨upper_open I,⟨infinity,rfl⟩,fun n =>
    ⟨tagged n i,⟨i,rfl⟩,⟨tagged n i,rfl⟩⟩⟩

def omitBlock (I : Type u) (n : ℕ) : Set (Layer I) := high '' (block I n)ᶜ

theorem omit_open (I : Type u) (n : ℕ) : IsOpen (omitBlock I n) := by
  have hl : low ⁻¹' omitBlock I n = ∅ := by
    ext b
    constructor
    · rintro ⟨a,_,he⟩
      cases he
    · simp
  have hh : high ⁻¹' omitBlock I n = (block I n)ᶜ := by
    ext b
    constructor
    · rintro ⟨a,ha,he⟩
      have hab : a = b := congrArg label he
      exact hab ▸ ha
    · intro hb
      exact ⟨b,hb,rfl⟩
  refine ⟨by rw [hl]; exact isOpen_empty,?_,by rw [hl]; exact empty_subset _⟩
  rw [hh]
  intro _
  refine ⟨{n},∅,countable_empty,?_⟩
  intro m hm b hb
  apply Or.inl
  intro hbad
  exact hm (Finset.mem_singleton.mpr ((row_block hb).symm.trans (row_block hbad)))

theorem omit_bad (I : Type u) (n : ℕ) : omitBlock I n ∉ Good I := by
  intro h
  obtain ⟨b,hb,a,ha,he⟩ := h.2.2 n
  have hab : a = b := congrArg label he
  exact ha (hab.symm ▸ hb)

theorem no_generator (I : Type u) [Uncountable I] :
    ¬ ∃ K : Set (Layer I), IsCompact K ∧ K ⊆ upper I ∧
      ∀ G : Set (Layer I), IsOpen G → K ⊆ G → G ∈ Good I := by
  rintro ⟨K,hK,hKU,hgen⟩
  obtain ⟨n,hn⟩ := ((label_image_finite K hK).image row).exists_not_mem
  have hsub : K ⊆ omitBlock I n := by
    intro y hy
    obtain ⟨b,rfl⟩ := hKU hy
    refine ⟨b,?_,rfl⟩
    intro hb
    exact hn ⟨b,⟨high b,hy,rfl⟩,row_block hb⟩
  exact omit_bad I n (hgen _ (omit_open I n) hsub)

/-- No compact A, not even a different choice of A, can activate the core. -/
theorem all_cores_fail (I : Type u) [Uncountable I]
    (A : Set (Layer I)) (hA : IsCompact A) :
    upper I ∉ Core (Good I) A := by
  intro h
  exact no_generator I (trace_recover (Good I) (good_compact I)
    A (upper I) h (layer_traces I A hA))

theorem layer_not_consonant (I : Type u) [Uncountable I] : ¬ Consonant (Layer I) :=
  fun h => no_generator I (h (Good I) (good_compact I) (upper I) (upper_good I))

/-- Discrete two-point target. -/
def Two := Bool
instance : TopologicalSpace Two := ⊥
instance : DiscreteTopology Two := ⟨rfl⟩

theorem layer_two_consonant (I : Type u) :
    coTopology (Layer I) Two = isTopology (Layer I) Two := by
  apply (clopen_tests_iff (true : Two) (false : Two) {true}
    (isOpen_discrete _) (by simp) (by simp)
    (fun f hf W _ => (isClosed_discrete W).preimage hf)).mpr
  exact layer_mask_tests I

/-- Explicit ZFC instance: powerset of N is uncountable. -/
theorem counterexample :
    ∃ (Y : Type) (_t : TopologicalSpace Y),
      @coTopology Y Two _t inferInstance = @isTopology Y Two _t inferInstance ∧
      @TraceConsonant Y _t ∧ ¬ @Consonant Y _t := by
  haveI : Uncountable (Set ℕ) := by
    apply uncountable_iff_forall_not_surjective.mpr
    intro f hf
    obtain ⟨n,hn⟩ := hf {k : ℕ | k ∉ f k}
    by_cases h : n ∈ f n
    · have hd : n ∈ {k : ℕ | k ∉ f k} := by
        rw [← hn]
        exact h
      exact hd h
    · apply h
      rw [hn]
      exact h
  exact ⟨Layer (Set ℕ),inferInstance,layer_two_consonant _,
    layer_traces _,layer_not_consonant _⟩

#print axioms section_clopen_tests
#print axioms finite_consonant
#print axioms prime_compact_finite
#print axioms prime_consonant
#print axioms block_not_countable
#print axioms layer_clopen
#print axioms layer_mask_tests
#print axioms hull_finite
#print axioms layer_traces
#print axioms good_compact
#print axioms upper_good
#print axioms no_generator
#print axioms all_cores_fail
#print axioms layer_not_consonant
#print axioms layer_two_consonant
#print axioms counterexample

end P76TraceCounterexample
