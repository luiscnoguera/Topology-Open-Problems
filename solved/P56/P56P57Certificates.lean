import Mathlib

/-! P56/P57: topology-free rectangular certificates. All topology objects here
are ordinary Mathlib TopologicalSpace structures. A family of labelled spaces
encodes all labels on each parameter space in the given class. -/
namespace TestSpaceCertificates
open Set Topology TopologicalSpace
universe u
set_option autoImplicit false
set_option maxHeartbeats 1000000

structure Labelled (M : Type u) where
  carrier : Type u
  topology : TopologicalSpace carrier
  label : carrier → M

structure RectSpec (M : Type u) where
  Test : M → Type u
  allowed : ∀ f, Test f → Set (Set M)
  centered : ∀ f i, ∃ R ∈ allowed f i, f ∈ R

variable {M : Type u} (S : RectSpec M)

def Local (s : Labelled M) (x : s.carrier) (H : Set M) : Prop :=
  ∃ U : Set s.carrier, s.topology.IsOpen U ∧ x ∈ U ∧ U ⊆ s.label ⁻¹' H

theorem open_of_local {T : Type u} (t : TopologicalSpace T) (U : Set T)
    (h : ∀ x ∈ U, ∃ V, t.IsOpen V ∧ x ∈ V ∧ V ⊆ U) : t.IsOpen U := by
  have he : U = ⋃₀ {V : Set T | t.IsOpen V ∧ V ⊆ U} := by
    ext x
    constructor
    · intro hx
      obtain ⟨V, ho, hv, hs⟩ := h x hx
      exact mem_sUnion.mpr ⟨V, ⟨ho, hs⟩, hv⟩
    · intro hx
      obtain ⟨V, hV, hxV⟩ := mem_sUnion.mp hx
      exact hV.2 hxV
  rw [he]
  exact t.isOpen_sUnion _ (fun _ hV => hV.1)

def RC (s : Labelled M) : Prop :=
  ∀ x (i : S.Test (s.label x)), ∃ R ∈ S.allowed (s.label x) i, Local s x R

def Hits (s : Labelled M) (x : s.carrier) (B : Set M) : Prop :=
  ∀ U : Set s.carrier, s.topology.IsOpen U → x ∈ U →
    ∃ z ∈ U, s.label z ∈ B

def Step (F : Set (Labelled M)) (B : Set M) : Set M :=
  {f | f ∈ B ∨ ∃ s ∈ F, RC S s ∧ ∃ x, s.label x = f ∧ Hits s x B}

theorem step_extensive (F : Set (Labelled M)) (B : Set M) :
    B ⊆ Step S F B := fun _ h => Or.inl h

theorem step_mono (F : Set (Labelled M)) : Monotone (Step S F) := by
  intro B C h f hf
  rcases hf with hb | ⟨s, hs, hr, x, he, hh⟩
  · exact Or.inl (h hb)
  · right
    refine ⟨s, hs, hr, x, he, ?_⟩
    intro U ho hx
    obtain ⟨z, hz, hb⟩ := hh U ho hx
    exact ⟨z, hz, h hb⟩

/-- Least pre-fixed superset; no idempotence hypothesis on the first step. -/
def Sat (D : Set M → Set M) (B : Set M) : Set M :=
  {f | ∀ C : Set M, B ⊆ C → D C ⊆ C → f ∈ C}

theorem sat_contains (D : Set M → Set M) (B : Set M) : B ⊆ Sat D B :=
  fun _ h _ hBC _ => hBC h

theorem sat_least (D : Set M → Set M) {B C : Set M}
    (hBC : B ⊆ C) (hC : D C ⊆ C) : Sat D B ⊆ C :=
  fun _ h => h C hBC hC

theorem sat_prefixed (D : Set M → Set M) (hm : Monotone D) (B : Set M) :
    D (Sat D B) ⊆ Sat D B := by
  intro f hf C hBC hC
  exact hC (hm (sat_least D hBC hC) hf)

theorem sat_step (D : Set M → Set M) (hm : Monotone D) (B : Set M) :
    D B ⊆ Sat D B :=
  (hm (sat_contains D B)).trans (sat_prefixed D hm B)

theorem saturation_mutual_iff (D E : Set M → Set M)
    (hD : Monotone D) (hE : Monotone E) :
    (∀ B, D B ⊆ Sat E B ∧ E B ⊆ Sat D B) ↔
      ∀ B, (D B ⊆ B ↔ E B ⊆ B) := by
  constructor
  · intro h B
    constructor
    · intro hb
      exact (h B).2.trans (sat_least D (Subset.rfl) hb)
    · intro hb
      exact (h B).1.trans (sat_least E (Subset.rfl) hb)
  · intro h B
    constructor
    · exact (hD (sat_contains E B)).trans
        ((h (Sat E B)).mpr (sat_prefixed E hE B))
    · exact (hE (sat_contains D B)).trans
        ((h (Sat D B)).mp (sat_prefixed D hD B))

def Profile (s : Labelled M) : TopologicalSpace M where
  IsOpen U := s.topology.IsOpen (s.label ⁻¹' U)
  isOpen_univ := by
    rw [preimage_univ]
    exact s.topology.isOpen_univ
  isOpen_inter U V hu hv := by
    exact s.topology.isOpen_inter _ _ hu hv
  isOpen_sUnion A ha := by
    letI : TopologicalSpace s.carrier := s.topology
    change IsOpen (s.label ⁻¹' ⋃₀ A)
    rw [preimage_sUnion]
    apply isOpen_iUnion
    intro U
    apply isOpen_iUnion
    intro hU
    exact ha U hU

def OpenLe (t q : TopologicalSpace M) : Prop :=
  ∀ U, t.IsOpen U → q.IsOpen U

theorem openLe_refl (t : TopologicalSpace M) : OpenLe t t := fun _ h => h

theorem openLe_trans {t q r : TopologicalSpace M}
    (h : OpenLe t q) (k : OpenLe q r) : OpenLe t r :=
  fun U hu => k U (h U hu)

def Splits (F : Set (Labelled M)) (t : TopologicalSpace M) : Prop :=
  ∀ s ∈ F, RC S s → OpenLe t (Profile s)

def Admits (F : Set (Labelled M)) (t : TopologicalSpace M) : Prop :=
  ∀ s ∈ F, OpenLe t (Profile s) → RC S s

def Greatest (F : Set (Labelled M)) : TopologicalSpace M where
  IsOpen U := ∀ s ∈ F, RC S s → (Profile s).IsOpen U
  isOpen_univ := by
    intro s _ _
    exact (Profile s).isOpen_univ
  isOpen_inter U V hu hv := by
    intro s hs hr
    exact (Profile s).isOpen_inter _ _ (hu s hs hr) (hv s hs hr)
  isOpen_sUnion A ha := by
    intro s hs hr
    exact (Profile s).isOpen_sUnion _ (fun U hu => ha U hu s hs hr)

theorem splits_greatest_iff (F : Set (Labelled M)) (t : TopologicalSpace M) :
    Splits S F t ↔ OpenLe t (Greatest S F) := by
  constructor
  · intro h U hu s hs hr
    exact h s hs hr U hu
  · intro h s hs hr U hu
    exact h U hu s hs hr

theorem step_closed_iff (F : Set (Labelled M)) (B : Set M) :
    Step S F B ⊆ B ↔ (Greatest S F).IsOpen Bᶜ := by
  classical
  constructor
  · intro h s hs hr
    apply open_of_local s.topology
    intro x hx
    have hnot : s.label x ∉ B := hx
    have nh : ¬ Hits s x B := by
      intro hh
      exact hnot (h (Or.inr ⟨s, hs, hr, x, rfl, hh⟩))
    unfold Hits at nh
    push_neg at nh
    obtain ⟨U, ho, hxU, hU⟩ := nh
    exact ⟨U, ho, hxU, fun z hz => hU z hz⟩
  · intro h f hf
    rcases hf with hb | ⟨s, hs, hr, x, he, hh⟩
    · exact hb
    · by_contra hn
      have hx : x ∈ s.label ⁻¹' Bᶜ := by
        change s.label x ∉ B
        rwa [he]
      obtain ⟨z, hz, hb⟩ := hh _ (h s hs hr) hx
      exact hz hb

theorem splits_equiv_fixed (F G : Set (Labelled M)) :
    (∀ t : TopologicalSpace M, Splits S F t ↔ Splits S G t) ↔
    ∀ B, (Step S F B ⊆ B ↔ Step S G B ⊆ B) := by
  classical
  constructor
  · intro h B
    have hf : OpenLe (Greatest S F) (Greatest S G) :=
      (splits_greatest_iff S G _).mp ((h _).mp
        ((splits_greatest_iff S F _).mpr (openLe_refl _)))
    have hg : OpenLe (Greatest S G) (Greatest S F) :=
      (splits_greatest_iff S F _).mp ((h _).mpr
        ((splits_greatest_iff S G _).mpr (openLe_refl _)))
    rw [step_closed_iff, step_closed_iff]
    exact ⟨hf _, hg _⟩
  · intro h t
    have hopen : ∀ U : Set M, ((Greatest S F).IsOpen U ↔ (Greatest S G).IsOpen U) := by
      intro U
      have hh := h Uᶜ
      rw [step_closed_iff, step_closed_iff, compl_compl] at hh
      exact hh
    rw [splits_greatest_iff, splits_greatest_iff]
    exact ⟨fun ht U hu => (hopen U).mp (ht U hu),
      fun ht U hu => (hopen U).mpr (ht U hu)⟩

def BadProfiles (F : Set (Labelled M)) : Set (TopologicalSpace M) :=
  {q | ∃ s ∈ F, ¬ RC S s ∧ q = Profile s}

theorem not_admits_iff (F : Set (Labelled M)) (t : TopologicalSpace M) :
    ¬ Admits S F t ↔ ∃ q ∈ BadProfiles S F, OpenLe t q := by
  classical
  constructor
  · intro h
    unfold Admits at h
    push_neg at h
    obtain ⟨s, hs, hc, hn⟩ := h
    exact ⟨Profile s, ⟨s, hs, hn, rfl⟩, hc⟩
  · rintro ⟨q, ⟨s, hs, hn, rfl⟩, hc⟩ ha
    exact hn (ha s hs hc)

def Cofinal (F G : Set (Labelled M)) : Prop :=
  ∀ q ∈ BadProfiles S F, ∃ r ∈ BadProfiles S G, OpenLe q r

theorem admits_equiv_profiles (F G : Set (Labelled M)) :
    (∀ t : TopologicalSpace M, Admits S F t ↔ Admits S G t) ↔
    Cofinal S F G ∧ Cofinal S G F := by
  classical
  constructor
  · intro h
    constructor
    · intro q hq
      exact (not_admits_iff S G q).mp
        (fun ha => (not_admits_iff S F q).mpr ⟨q,hq,openLe_refl q⟩ ((h q).mpr ha))
    · intro q hq
      exact (not_admits_iff S F q).mp
        (fun ha => (not_admits_iff S G q).mpr ⟨q,hq,openLe_refl q⟩ ((h q).mp ha))
  · rintro ⟨hfg,hgf⟩ t
    constructor
    · intro ha
      by_contra hn
      obtain ⟨q,hq,htq⟩ := (not_admits_iff S G t).mp hn
      obtain ⟨r,hr,hqr⟩ := hgf q hq
      exact (not_admits_iff S F t).mpr ⟨r,hr,openLe_trans htq hqr⟩ ha
    · intro ha
      by_contra hn
      obtain ⟨q,hq,htq⟩ := (not_admits_iff S F t).mp hn
      obtain ⟨r,hr,hqr⟩ := hfg q hq
      exact (not_admits_iff S G t).mpr ⟨r,hr,openLe_trans htq hqr⟩ ha

def Equivalent (F G : Set (Labelled M)) : Prop :=
  ∀ t : TopologicalSpace M,
    (Splits S F t ↔ Splits S G t) ∧ (Admits S F t ↔ Admits S G t)

theorem P56 (F G : Set (Labelled M)) :
    Equivalent S F G ↔
      (∀ B, Step S F B ⊆ Sat (Step S G) B ∧
        Step S G B ⊆ Sat (Step S F) B) ∧
      (Cofinal S F G ∧ Cofinal S G F) := by
  have hs := (splits_equiv_fixed S F G).trans
    (saturation_mutual_iff (Step S F) (Step S G)
      (step_mono S F) (step_mono S G)).symm
  have ha := admits_equiv_profiles S F G
  constructor
  · intro h
    exact ⟨hs.mp (fun t => (h t).1), ha.mp (fun t => (h t).2)⟩
  · intro h t
    exact ⟨hs.mpr h.1 t, ha.mpr h.2 t⟩

/-! Universal splitting: simultaneous rectangular choices and their
one-point realization. -/
def FIP (B : Set M) {I : Type u} (p : I → Set M) : Prop :=
  ∀ L : List I, ∃ g ∈ B, ∀ i ∈ L, g ∈ p i

def D (B : Set M) : Set M :=
  {f | ∃ p : S.Test f → Set M,
    (∀ i, p i ∈ S.allowed f i ∧ f ∈ p i) ∧ FIP B p}

theorem D_extensive (B : Set M) : B ⊆ D S B := by
  classical
  intro f hf
  choose p hp hcenter using S.centered f
  exact ⟨p, fun i => ⟨hp i,hcenter i⟩,
    fun _ => ⟨f,hf,fun i _ => hcenter i⟩⟩

theorem local_center {s : Labelled M} {x : s.carrier} {R : Set M}
    (h : Local s x R) : s.label x ∈ R := by
  obtain ⟨U,_,hx,hs⟩ := h
  exact hs hx

theorem local_finite {s : Labelled M} {x : s.carrier} {I : Type u}
    (p : I → Set M) (h : ∀ i, Local s x (p i)) (L : List I) :
    Local s x {g | ∀ i ∈ L, g ∈ p i} := by
  induction L with
  | nil =>
    exact ⟨univ,s.topology.isOpen_univ,mem_univ _,by simp⟩
  | cons i L ih =>
    obtain ⟨U,hU,hxU,hsU⟩ := h i
    obtain ⟨V,hV,hxV,hsV⟩ := ih
    refine ⟨U ∩ V,s.topology.isOpen_inter _ _ hU hV,⟨hxU,hxV⟩,?_⟩
    intro z hz j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact hsU hz.1
    · exact hsV hz.2 j hj

theorem step_le_D (F : Set (Labelled M)) (B : Set M) :
    Step S F B ⊆ D S B := by
  classical
  intro f hf
  rcases hf with hb | ⟨s,_,hr,x,he,hh⟩
  · exact D_extensive S B hb
  · subst f
    choose p hp hloc using hr x
    refine ⟨p,fun i => ⟨hp i,local_center (hloc i)⟩,?_⟩
    intro L
    obtain ⟨U,ho,hx,hs⟩ := local_finite p hloc L
    obtain ⟨z,hz,hb⟩ := hh U ho hx
    exact ⟨s.label z,hb,hs hz⟩

/-- Option M has isolated labelled points and one distinguished point.
Only points of B appear in the basic neighborhoods of the distinguished
point. Extra isolated points outside B are harmless. -/
def PrimeTopology (B : Set M) {I : Type u} (p : I → Set M) :
    TopologicalSpace (Option M) where
  IsOpen U := none ∈ U → ∃ L : List I,
    ∀ b ∈ B, (∀ i ∈ L, b ∈ p i) → some b ∈ U
  isOpen_univ := fun _ => ⟨[],fun _ _ _ => mem_univ _⟩
  isOpen_inter U V hU hV hn := by
    obtain ⟨L,hL⟩ := hU hn.1
    obtain ⟨K,hK⟩ := hV hn.2
    refine ⟨L ++ K,?_⟩
    intro b hb hp
    exact ⟨hL b hb (fun i hi => hp i (List.mem_append.mpr (Or.inl hi))),
      hK b hb (fun i hi => hp i (List.mem_append.mpr (Or.inr hi)))⟩
  isOpen_sUnion A hA hn := by
    obtain ⟨U,hU,hnU⟩ := mem_sUnion.mp hn
    obtain ⟨L,hL⟩ := hA U hU hnU
    exact ⟨L,fun b hb hp => mem_sUnion.mpr ⟨U,hU,hL b hb hp⟩⟩

def Prime (B : Set M) (f : M) (p : S.Test f → Set M) : Labelled M :=
  ⟨Option M, PrimeTopology B p, fun x => x.getD f⟩

theorem prime_RC (B : Set M) (f : M) (p : S.Test f → Set M)
    (hp : ∀ i, p i ∈ S.allowed f i ∧ f ∈ p i) : RC S (Prime S B f p) := by
  intro x
  cases x with
  | none =>
    intro i
    change S.Test f at i
    refine ⟨p i,(hp i).1,?_⟩
    let U : Set (Option M) := {x | x = none ∨ ∃ b ∈ B, x = some b ∧ b ∈ p i}
    refine ⟨U,?_,Or.inl rfl,?_⟩
    · intro _
      refine ⟨[i],?_⟩
      intro b hb hbi
      exact Or.inr ⟨b,hb,rfl,hbi i (by simp)⟩
    · intro z hz
      rcases hz with hz | ⟨b,_,hz,hbi⟩
      · subst z
        exact (hp i).2
      · subst z
        exact hbi
  | some g =>
    intro i
    change S.Test g at i
    obtain ⟨R,hR,hg⟩ := S.centered g i
    refine ⟨R,hR,{some g},?_,by simp,?_⟩
    · intro hn
      simp at hn
    · intro z hz
      have he : z = some g := mem_singleton_iff.mp hz
      subst z
      exact hg

theorem prime_hits (B : Set M) (f : M) (p : S.Test f → Set M)
    (hf : FIP B p) : Hits (Prime S B f p) none B := by
  intro U hU hn
  obtain ⟨L,hL⟩ := hU hn
  obtain ⟨b,hb,hp⟩ := hf L
  exact ⟨some b,hL b hb hp,hb⟩

theorem universal_step_eq_D (B : Set M) :
    Step S (univ : Set (Labelled M)) B = D S B := by
  apply Subset.antisymm (step_le_D S _ B)
  rintro f ⟨p,hp,hF⟩
  exact Or.inr ⟨Prime S B f p,mem_univ _,prime_RC S B f p hp,
    none,rfl,prime_hits S B f p hF⟩

/-! Universal admissibility: a proper filter centered at its marked
point. The filter axioms are explicit, not extra logical axioms. -/
structure Centered (f : M) (H : Set (Set M)) : Prop where
  univ_mem : univ ∈ H
  mono : ∀ U ∈ H, ∀ V, U ⊆ V → V ∈ H
  inter : ∀ U ∈ H, ∀ V ∈ H, U ∩ V ∈ H
  center : ∀ U ∈ H, f ∈ U

def Bad (f : M) (H : Set (Set M)) : Prop :=
  ∃ i : S.Test f, ∀ R ∈ S.allowed f i, R ∉ H

def CenterTopology (f : M) (H : Set (Set M)) (h : Centered f H) :
    TopologicalSpace M where
  IsOpen U := f ∈ U → U ∈ H
  isOpen_univ := fun _ => h.univ_mem
  isOpen_inter U V hu hv hf := h.inter U (hu hf.1) V (hv hf.2)
  isOpen_sUnion A ha hf := by
    obtain ⟨U,hU,hfU⟩ := mem_sUnion.mp hf
    exact h.mono U (ha U hU hfU) _ (fun _ hx => mem_sUnion.mpr ⟨U,hU,hx⟩)

def Identity (t : TopologicalSpace M) : Labelled M := ⟨M,t,id⟩

def Neigh (t : TopologicalSpace M) (f : M) : Set (Set M) :=
  {R | ∃ U : Set M, t.IsOpen U ∧ f ∈ U ∧ U ⊆ R}

theorem neigh_centered (t : TopologicalSpace M) (f : M) :
    Centered f (Neigh t f) := by
  constructor
  · exact ⟨univ,t.isOpen_univ,mem_univ _,Subset.rfl⟩
  · rintro R ⟨U,ho,hf,hs⟩ V hRV
    exact ⟨U,ho,hf,hs.trans hRV⟩
  · rintro R ⟨U,hu,hfu,hsu⟩ Q ⟨V,hv,hfv,hsv⟩
    exact ⟨U ∩ V,t.isOpen_inter _ _ hu hv,⟨hfu,hfv⟩,
      fun x hx => ⟨hsu hx.1,hsv hx.2⟩⟩
  · rintro R ⟨U,_,hf,hs⟩
    exact hs hf

theorem center_neigh (f : M) (H : Set (Set M)) (h : Centered f H) :
    Neigh (CenterTopology f H h) f = H := by
  ext R
  constructor
  · rintro ⟨U,ho,hf,hs⟩
    exact h.mono U (ho hf) R hs
  · intro hr
    exact ⟨R,fun _ => hr,h.center R hr,Subset.rfl⟩

theorem universal_admits_iff (t : TopologicalSpace M) :
    Admits S (univ : Set (Labelled M)) t ↔ RC S (Identity t) := by
  constructor
  · intro h
    exact h (Identity t) (mem_univ _) (fun U hu => hu)
  · intro h s _ hc x i
    obtain ⟨R,hR,U,hU,hxU,hs⟩ := h (s.label x) i
    exact ⟨R,hR,s.label ⁻¹' U,hc U hU,hxU,fun z hz => hs hz⟩

theorem identity_bad_iff (t : TopologicalSpace M) :
    ¬ RC S (Identity t) ↔ ∃ f, Bad S f (Neigh t f) := by
  classical
  unfold RC Bad
  change (¬ ∀ (f : M) (i : S.Test f), ∃ R ∈ S.allowed f i, R ∈ Neigh t f) ↔ _
  push_neg
  rfl

def FilterWitness (s : Labelled M) (f : M) (H : Set (Set M)) : Prop :=
  (∀ g : M, g ≠ f → s.topology.IsOpen (s.label ⁻¹' {g})) ∧
  (∀ U ∈ H, s.topology.IsOpen (s.label ⁻¹' U)) ∧
  ∃ x : s.carrier, s.label x = f ∧
    ∃ i : S.Test (s.label x), ∀ R ∈ S.allowed (s.label x) i, ¬ Local s x R

def Detect (F : Set (Labelled M)) : Prop :=
  ∀ f H, Centered f H → Bad S f H → ∃ s ∈ F, FilterWitness S s f H

theorem witness_cont (s : Labelled M) (f : M) (H : Set (Set M))
    (h : Centered f H) (hw : FilterWitness S s f H) :
    OpenLe (CenterTopology f H h) (Profile s) := by
  classical
  intro U hu
  by_cases hf : f ∈ U
  · exact hw.2.1 U (hu hf)
  · apply open_of_local s.topology
    intro x hx
    have hn : s.label x ≠ f := fun he => hf (he ▸ hx)
    refine ⟨s.label ⁻¹' {s.label x},hw.1 _ hn,by simp,?_⟩
    intro z hz
    have he : s.label z = s.label x := mem_singleton_iff.mp hz
    change s.label z ∈ U
    rw [he]
    exact hx

theorem witness_bad (s : Labelled M) (f : M) (H : Set (Set M))
    (h : FilterWitness S s f H) : ¬ RC S s := by
  rintro hr
  obtain ⟨x,_,i,hn⟩ := h.2.2
  obtain ⟨R,hR,hl⟩ := hr x i
  exact hn R hR hl

theorem bad_cont_witness (s : Labelled M) (f : M) (H : Set (Set M))
    (h : Centered f H) (hc : OpenLe (CenterTopology f H h) (Profile s))
    (hb : ¬ RC S s) : FilterWitness S s f H := by
  classical
  have hs : ∀ g : M, g ≠ f → s.topology.IsOpen (s.label ⁻¹' {g}) := by
    intro g hg
    apply hc
    intro hf
    exact False.elim (hg (mem_singleton_iff.mp hf).symm)
  refine ⟨hs,fun U hU => hc U (fun _ => hU),?_⟩
  unfold RC at hb
  push_neg at hb
  obtain ⟨x,i,hn⟩ := hb
  refine ⟨x,?_,i,hn⟩
  by_contra he
  obtain ⟨R,hR,hcR⟩ := S.centered (s.label x) i
  apply hn R hR
  refine ⟨s.label ⁻¹' {s.label x},hs _ he,by simp,?_⟩
  intro z hz
  have hze : s.label z = s.label x := mem_singleton_iff.mp hz
  change s.label z ∈ R
  rwa [hze]

theorem universal_admits_detect (F : Set (Labelled M)) :
    (∀ t : TopologicalSpace M, Admits S F t ↔ Admits S (univ : Set (Labelled M)) t) ↔
    Detect S F := by
  classical
  constructor
  · intro h f H hc hb
    let t := CenterTopology f H hc
    have hn : ¬ RC S (Identity t) := (identity_bad_iff S t).mpr
      ⟨f,by simpa only [t,center_neigh f H hc] using hb⟩
    have ha : ¬ Admits S F t := fun ht => hn ((universal_admits_iff S t).mp ((h t).mp ht))
    obtain ⟨q,⟨s,hs,hr,rfl⟩,ht⟩ := (not_admits_iff S F t).mp ha
    exact ⟨s,hs,bad_cont_witness S s f H hc ht hr⟩
  · intro h t
    constructor
    · intro ht
      apply (universal_admits_iff S t).mpr
      by_contra hn
      obtain ⟨f,hb⟩ := (identity_bad_iff S t).mp hn
      let H := Neigh t f
      let hc := neigh_centered t f
      obtain ⟨s,hs,hw⟩ := h f H hc hb
      have hl : OpenLe t (CenterTopology f H hc) := by
        intro U hu hf
        exact ⟨U,hu,hf,Subset.rfl⟩
      exact witness_bad S s f H hw (ht s hs (openLe_trans hl (witness_cont S s f H hc hw)))
    · intro ht s hs hc
      exact ht s (mem_univ s) hc

theorem universal_splits_iff (F : Set (Labelled M)) :
    (∀ t : TopologicalSpace M, Splits S F t ↔ Splits S (univ : Set (Labelled M)) t) ↔
    ∀ B, D S B ⊆ Sat (Step S F) B := by
  rw [splits_equiv_fixed]
  constructor
  · intro h B
    rw [← universal_step_eq_D S B]
    exact (step_mono S (univ : Set (Labelled M)) (sat_contains (Step S F) B)).trans
      ((h (Sat (Step S F) B)).mp (sat_prefixed (Step S F) (step_mono S F) B))
  · intro h B
    constructor
    · intro hb
      rw [universal_step_eq_D]
      exact (h B).trans (sat_least (Step S F) Subset.rfl hb)
    · intro hb
      rw [universal_step_eq_D] at hb
      exact (step_le_D S F B).trans hb

theorem P57 (F : Set (Labelled M)) :
    Equivalent S F (univ : Set (Labelled M)) ↔
      (∀ B, D S B ⊆ Sat (Step S F) B) ∧ Detect S F := by
  constructor
  · intro h
    exact ⟨(universal_splits_iff S F).mp (fun t => (h t).1),
      (universal_admits_detect S F).mp (fun t => (h t).2)⟩
  · intro h t
    exact ⟨(universal_splits_iff S F).mpr h.1 t,
      (universal_admits_detect S F).mpr h.2 t⟩

/-! Actual rectangles on continuous maps. The following bridge uses
no regularity or nonemptiness hypotheses. -/
section Concrete
variable (Y Z : Type u) [TopologicalSpace Y] [TopologicalSpace Z]

def Rect (V : Set Y) (W : Set Z) : Set C(Y,Z) := {g | ∀ y ∈ V, g y ∈ W}

def Concrete : RectSpec C(Y,Z) where
  Test f := {i : Y × Set Z // IsOpen i.2 ∧ f i.1 ∈ i.2}
  allowed f i := {R | ∃ V : Set Y, IsOpen V ∧ i.1.1 ∈ V ∧ R = Rect Y Z V i.1.2}
  centered f i := by
    refine ⟨Rect Y Z (f ⁻¹' i.1.2) i.1.2,?_,?_⟩
    · exact ⟨f ⁻¹' i.1.2,i.2.1.preimage f.continuous,i.2.2,rfl⟩
    · exact fun _ hy => hy

def Joint (s : Labelled C(Y,Z)) : Prop :=
  letI : TopologicalSpace s.carrier := s.topology
  Continuous (fun p : s.carrier × Y => s.label p.1 p.2)

/-- A direct proof of the product-open rectangle characterization. -/
theorem concrete_RC_iff (s : Labelled C(Y,Z)) :
    RC (Concrete Y Z) s ↔ Joint Y Z s := by
  letI : TopologicalSpace s.carrier := s.topology
  constructor
  · intro h
    apply continuous_def.mpr
    intro W hW
    apply open_of_local (inferInstance : TopologicalSpace (s.carrier × Y))
    rintro ⟨x,y⟩ hxy
    let i : (Concrete Y Z).Test (s.label x) := ⟨(y,W),hW,hxy⟩
    obtain ⟨R,⟨V,hV,hy,rfl⟩,U,hU,hx,hs⟩ := h x i
    have hu : IsOpen U := hU
    exact ⟨U ×ˢ V,hu.prod hV,⟨hx,hy⟩,fun p hp => hs hp.1 p.2 hp.2⟩
  · intro h x i
    have ho : IsOpen ((fun p : s.carrier × Y => s.label p.1 p.2) ⁻¹' i.1.2) :=
      h.isOpen_preimage _ i.2.1
    obtain ⟨U,V,hU,hV,hx,hy,hsub⟩ :=
      isOpen_prod_iff.mp ho x i.1.1 i.2.2
    refine ⟨Rect Y Z V i.1.2,⟨V,hV,hy,rfl⟩,U,hU,hx,
      ?_⟩
    intro z hz y hy'
    have hp : (z,y) ∈ U ×ˢ V := ⟨hz,hy'⟩
    exact hsub hp

/-- A fixed space contributes all its continuous-map labels, not just
one chosen label. A general class contributes the union of these families. -/
def LabelsOn (X : Type u) (t : TopologicalSpace X) : Set (Labelled C(Y,Z)) :=
  Set.range (fun g : X → C(Y,Z) => (⟨X,t,g⟩ : Labelled C(Y,Z)))

def BookSplits (F : Set (Labelled C(Y,Z))) (t : TopologicalSpace C(Y,Z)) : Prop :=
  ∀ s ∈ F, Joint Y Z s → @Continuous s.carrier C(Y,Z) s.topology t s.label

def BookAdmits (F : Set (Labelled C(Y,Z))) (t : TopologicalSpace C(Y,Z)) : Prop :=
  ∀ s ∈ F, @Continuous s.carrier C(Y,Z) s.topology t s.label → Joint Y Z s

theorem profile_cont_iff (s : Labelled C(Y,Z)) (t : TopologicalSpace C(Y,Z)) :
    @Continuous s.carrier C(Y,Z) s.topology t s.label ↔ OpenLe t (Profile s) := by
  letI : TopologicalSpace s.carrier := s.topology
  letI : TopologicalSpace C(Y,Z) := t
  change Continuous s.label ↔ ∀ U : Set C(Y,Z), IsOpen U → IsOpen (s.label ⁻¹' U)
  exact continuous_def

theorem book_splits_iff (F : Set (Labelled C(Y,Z))) (t : TopologicalSpace C(Y,Z)) :
    BookSplits Y Z F t ↔ Splits (Concrete Y Z) F t := by
  constructor
  · intro h s hs hr
    exact (profile_cont_iff Y Z s t).mp (h s hs ((concrete_RC_iff Y Z s).mp hr))
  · intro h s hs hj
    exact (profile_cont_iff Y Z s t).mpr (h s hs ((concrete_RC_iff Y Z s).mpr hj))

theorem book_admits_iff (F : Set (Labelled C(Y,Z))) (t : TopologicalSpace C(Y,Z)) :
    BookAdmits Y Z F t ↔ Admits (Concrete Y Z) F t := by
  constructor
  · intro h s hs hc
    exact (concrete_RC_iff Y Z s).mpr (h s hs ((profile_cont_iff Y Z s t).mpr hc))
  · intro h s hs hc
    exact (concrete_RC_iff Y Z s).mp (h s hs ((profile_cont_iff Y Z s t).mp hc))

def BookEquivalent (F G : Set (Labelled C(Y,Z))) : Prop :=
  ∀ t : TopologicalSpace C(Y,Z),
    (BookSplits Y Z F t ↔ BookSplits Y Z G t) ∧
    (BookAdmits Y Z F t ↔ BookAdmits Y Z G t)

theorem book_equiv_iff (F G : Set (Labelled C(Y,Z))) :
    BookEquivalent Y Z F G ↔ Equivalent (Concrete Y Z) F G := by
  unfold BookEquivalent Equivalent
  simp only [book_splits_iff,book_admits_iff]

theorem P56_book (X : Type u) (tX : TopologicalSpace X) (G : Set (Labelled C(Y,Z))) :
    BookEquivalent Y Z (LabelsOn Y Z X tX) G ↔
      (∀ B, Step (Concrete Y Z) (LabelsOn Y Z X tX) B ⊆ Sat (Step (Concrete Y Z) G) B ∧
        Step (Concrete Y Z) G B ⊆ Sat (Step (Concrete Y Z) (LabelsOn Y Z X tX)) B) ∧
      (Cofinal (Concrete Y Z) (LabelsOn Y Z X tX) G ∧
        Cofinal (Concrete Y Z) G (LabelsOn Y Z X tX)) :=
  (book_equiv_iff Y Z _ _).trans (P56 (Concrete Y Z) _ _)

theorem P57_book (X : Type u) (tX : TopologicalSpace X) :
    BookEquivalent Y Z (LabelsOn Y Z X tX) (univ : Set (Labelled C(Y,Z))) ↔
      (∀ B, D (Concrete Y Z) B ⊆ Sat (Step (Concrete Y Z) (LabelsOn Y Z X tX)) B) ∧
      Detect (Concrete Y Z) (LabelsOn Y Z X tX) :=
  (book_equiv_iff Y Z _ _).trans (P57 (Concrete Y Z) _)

end Concrete

#print axioms saturation_mutual_iff
#print axioms step_closed_iff
#print axioms splits_equiv_fixed
#print axioms not_admits_iff
#print axioms admits_equiv_profiles
#print axioms P56
#print axioms step_le_D
#print axioms prime_RC
#print axioms prime_hits
#print axioms universal_step_eq_D
#print axioms center_neigh
#print axioms universal_admits_iff
#print axioms identity_bad_iff
#print axioms bad_cont_witness
#print axioms universal_admits_detect
#print axioms universal_splits_iff
#print axioms P57
#print axioms concrete_RC_iff
#print axioms book_splits_iff
#print axioms book_admits_iff
#print axioms book_equiv_iff
#print axioms P56_book
#print axioms P57_book
end TestSpaceCertificates
