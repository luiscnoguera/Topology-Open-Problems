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
  obtain ⟨S,hSK,hSc,hSi⟩ := (show K.Infinite from hn).exists_subset_countable_infinite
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
      · obtain ⟨G,hGo,hKG,hGH⟩ := hbad (insert b F) (hf.1.insert b)
          (by intro x hx; rcases Set.mem_insert_iff.mp hx with rfl | hx; exact hbU; exact (hf.2 hx).1)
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
        · by_contra h
          exact hx.2 (hmiss ⟨hx.1,h⟩)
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
      exact (prime_open p _).mpr (fun h => (hbU ((mem_singleton_iff.mp h).symm ▸ hx)).elim)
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

end P76TraceCounterexample
