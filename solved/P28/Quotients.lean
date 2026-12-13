import RelationalCertificates
/- Generalization of the P29 level construction in RelationalCertificates.
   Cells are arbitrary subsets of A. In particular no level countability
   or ambient open-cell assumption survives. -/
open BranchCategory Set
namespace QuotientBridge
set_option autoImplicit false

structure Levels (A : Set ℝ) (P : ℕ → Set (Set ℝ)) : Prop where
  disj : ∀ n, (P n).Pairwise Disjoint
  cover : ∀ n, ∀ x ∈ A, ∃ B ∈ P n, x ∈ B
  live : ∀ n, ∀ B ∈ P n, (B ∩ A).Nonempty
  order : ∀ n, ∀ B ∈ P n, ∀ C ∈ P n, B ≠ C →
    ∀ x ∈ B, ∀ y ∈ C, x < y → ∀ b ∈ B, ∀ c ∈ C, b < c
  parent : ∀ n, ∀ B ∈ P (n+1), ∃ C ∈ P n, B ⊆ C
  complete : ∀ f : ℕ → Set ℝ, (∀ n, f n∈P n) →
    (∀ n, f (n+1)⊆f n) → ∃! x, x∈A ∧ ∀ n, x∈f n

def QNode (P : ℕ → Set (Set ℝ)) := {p : ℕ × Set ℝ // p.2 ∈ P p.1}

namespace QNode
variable {P : ℕ → Set (Set ℝ)}

def level (t : QNode P) : ℕ := t.val.1
def cell (t : QNode P) : Set ℝ := t.val.2

theorem cell_mem (t : QNode P) : t.cell ∈ P t.level := t.property

theorem ext_node {t u : QNode P} (hl : t.level=u.level) (hc : t.cell=u.cell) :
    t=u := Subtype.ext (Prod.ext hl hc)

instance : PartialOrder (QNode P) where
  le t u := t.level ≤ u.level ∧ u.cell ⊆ t.cell
  le_refl _ := ⟨le_rfl,Subset.rfl⟩
  le_trans _ _ _ h k := ⟨h.1.trans k.1,k.2.trans h.2⟩
  le_antisymm t u h k := ext_node (le_antisymm h.1 k.1) (Subset.antisymm k.2 h.2)

theorem same_level (A : Set ℝ) (h : Levels A P) {t u : QNode P}
    (hl : t.level=u.level) {x : ℝ} (ht : x∈t.cell) (hu : x∈u.cell) : t=u := by
  apply ext_node hl
  by_contra hn
  have huP : u.cell∈P t.level := hl.symm ▸ u.cell_mem
  exact Set.disjoint_left.mp (h.disj t.level t.cell_mem huP hn) ht hu

theorem cell_nonempty (A : Set ℝ) (h : Levels A P) (t : QNode P) :
    (t.cell∩A).Nonempty := h.live _ _ t.cell_mem

noncomputable def atPoint (A : Set ℝ) (h : Levels A P) (x : A) (n : ℕ) : QNode P :=
  ⟨(n,Classical.choose (h.cover n x.val x.property)),
    (Classical.choose_spec (h.cover n x.val x.property)).1⟩

theorem atPoint_level (A : Set ℝ) (h : Levels A P) (x : A) (n : ℕ) :
    (atPoint A h x n).level=n := rfl

theorem atPoint_mem (A : Set ℝ) (h : Levels A P) (x : A) (n : ℕ) :
    x.val∈(atPoint A h x n).cell :=
  (Classical.choose_spec (h.cover n x.val x.property)).2

theorem atPoint_eq (A : Set ℝ) (h : Levels A P) (x : A) (t : QNode P)
    (hx : x.val∈t.cell) : atPoint A h x t.level=t :=
  same_level A h rfl (atPoint_mem A h x _) hx

theorem atPoint_step (A : Set ℝ) (h : Levels A P) (x : A) (n : ℕ) :
    atPoint A h x n ≤ atPoint A h x (n+1) := by
  let t := atPoint A h x (n+1)
  obtain ⟨B,hB,hsub⟩ := h.parent n t.cell t.cell_mem
  let u : QNode P := ⟨(n,B),hB⟩
  have hu : x.val∈u.cell := hsub (atPoint_mem A h x (n+1))
  have he : atPoint A h x n=u := same_level A h rfl (atPoint_mem A h x n) hu
  rw [he]
  exact ⟨Nat.le_succ _,hsub⟩

theorem atPoint_mono (A : Set ℝ) (h : Levels A P) (x : A) :
    Monotone (atPoint A h x) := monotone_nat_of_le_succ (atPoint_step A h x)

theorem common_point_compatible (A : Set ℝ) (h : Levels A P) (x : A)
    {t u : QNode P} (ht : x.val∈t.cell) (hu : x.val∈u.cell) :
    Compatible t u := by
  rw [← atPoint_eq A h x t ht,← atPoint_eq A h x u hu]
  rcases le_total t.level u.level with hl | hl
  · exact Or.inl (atPoint_mono A h x hl)
  · exact Or.inr (atPoint_mono A h x hl)

theorem ancestor_unique (A : Set ℝ) (h : Levels A P) (t : QNode P)
    (n : ℕ) (hn : n≤t.level) :
    ∃! u : QNode P, u.level=n ∧ u≤t := by
  obtain ⟨x,hxt,hxA⟩ := cell_nonempty A h t
  let z : A := ⟨x,hxA⟩
  refine ⟨atPoint A h z n,⟨rfl,?_⟩,?_⟩
  · rw [← atPoint_eq A h z t hxt]
    exact atPoint_mono A h z hn
  · intro u hu
    exact same_level A h hu.1 (hu.2.2 hxt) (atPoint_mem A h z n)

theorem point_maximal (A : Set ℝ) (h : Levels A P) (x : A) :
    MaxChain {t : QNode P | x.val∈t.cell} := by
  constructor
  · intro t ht u hu
    exact common_point_compatible A h x ht hu
  · intro t
    by_cases ht : x.val∈t.cell
    · exact Or.inl ht
    · refine Or.inr ⟨atPoint A h x t.level,atPoint_mem A h x _,?_⟩
      intro hc
      apply ht
      rcases hc with hc | hc
      · exact hc.2 (atPoint_mem A h x _)
      · have he : t=atPoint A h x t.level := by
          obtain ⟨y,hy,_⟩ := cell_nonempty A h t
          exact same_level A h rfl hy (hc.2 hy)
        rw [he]
        exact atPoint_mem A h x _

/-- Maximal chains visit every natural-number level. A bounded
chain extends by choosing any point of its highest cell. -/
theorem maximal_visits (A : Set ℝ) (hA : A.Nonempty) (h : Levels A P)
    (M : Set (QNode P)) (hM : MaxChain M) (n : ℕ) :
    ∃ t∈M, t.level=n := by
  classical
  have addable (s : QNode P) (hs : ∀ u∈M, Compatible s u) : s∈M := by
    rcases hM.2 s with hm | ⟨u,hu,hn⟩
    · exact hm
    · exact False.elim (hn (hs u hu))
  have high (k : ℕ) (t : QNode P) (ht : t∈M) (hk : k≤t.level) :
      ∃ s∈M, s.level=k := by
    obtain ⟨x,hxt,hxA⟩ := cell_nonempty A h t
    let z : A := ⟨x,hxA⟩
    let s := atPoint A h z k
    have hst : s≤t := by
      rw [← atPoint_eq A h z t hxt]
      exact atPoint_mono A h z hk
    refine ⟨s,addable s (fun u hu => ?_),rfl⟩
    rcases hM.1 t ht u hu with htu | hut
    · exact Or.inl (hst.trans htu)
    · exact common_point_compatible A h z (atPoint_mem A h z k) (hut.2 hxt)
  induction n with
  | zero =>
    by_cases hne : M.Nonempty
    · obtain ⟨t,ht⟩ := hne
      exact high 0 t ht (Nat.zero_le _)
    · obtain ⟨x,hx⟩ := hA
      refine ⟨atPoint A h ⟨x,hx⟩ 0,addable _ (fun u hu => False.elim (hne ⟨u,hu⟩)),rfl⟩
  | succ n ih =>
    by_cases hhigh : ∃ t∈M, n+1≤t.level
    · obtain ⟨t,ht,hn⟩ := hhigh
      exact high (n+1) t ht hn
    · obtain ⟨t,ht,hn⟩ := ih
      obtain ⟨x,hxt,hxA⟩ := cell_nonempty A h t
      let z : A := ⟨x,hxA⟩
      refine ⟨atPoint A h z (n+1),addable _ (fun u hu => ?_),rfl⟩
      have hul : u.level≤n := by
        by_contra hbad
        exact hhigh ⟨u,hu,by omega⟩
      have hut : u≤t := by
        rcases hM.1 u hu t ht with hut | htu
        · exact hut
        · have htl := htu.1
          have he : u.level=t.level := by omega
          have heu : u=t := by
            obtain ⟨y,hy,_⟩ := cell_nonempty A h u
            exact same_level A h he hy (htu.2 hy)
          exact heu.le
      exact common_point_compatible A h z (atPoint_mem A h z _) (hut.2 hxt)

theorem maximal_realized (A : Set ℝ) (hA : A.Nonempty) (h : Levels A P)
    (M : Set (QNode P)) (hM : MaxChain M) :
    ∃ x∈A, ∀ t : QNode P, x∈t.cell ↔ t∈M := by
  classical
  choose f hf hlev using maximal_visits A hA h M hM
  have hstep (n : ℕ) : f n≤f (n+1) := by
    rcases hM.1 (f n) (hf n) (f (n+1)) (hf _) with hs | hs
    · exact hs
    · have hl := hs.1
      rw [hlev,hlev] at hl
      omega
  have hmem (n : ℕ) : (f n).cell∈P n := by
    have hh := (f n).cell_mem
    rw [hlev n] at hh
    exact hh
  obtain ⟨x,hx,_⟩ := h.complete (fun n => (f n).cell) hmem (fun n => (hstep n).2)
  refine ⟨x,hx.1,fun t => ⟨?_,?_⟩⟩
  · intro ht
    have he : t=f t.level := same_level A h (hlev _).symm ht (hx.2 _)
    exact he.symm ▸ hf _
  · intro ht
    have he : t=f t.level := by
      rcases hM.1 t ht (f t.level) (hf _) with hle | hle
      · obtain ⟨y,hy,_⟩ := cell_nonempty A h (f t.level)
        exact same_level A h (hlev _).symm (hle.2 hy) hy
      · obtain ⟨y,hy,_⟩ := cell_nonempty A h t
        exact same_level A h (hlev _).symm hy (hle.2 hy)
    exact he.symm ▸ hx.2 _

theorem point_separated (A : Set ℝ) (h : Levels A P) (x y : A) (hne : x.val≠y.val) :
    ∃ t : QNode P, x.val∈t.cell ∧ y.val∉t.cell := by
  classical
  by_contra hn
  let f (n : ℕ) := (atPoint A h x n).cell
  obtain ⟨z,_,hu⟩ := h.complete f (fun n => (atPoint A h x n).cell_mem)
    (fun n => (atPoint_step A h x n).2)
  have hx : x.val=z := hu x.val ⟨x.property,atPoint_mem A h x⟩
  have hy : y.val=z := hu y.val ⟨y.property,fun n => by
    by_contra hbad
    exact hn ⟨atPoint A h x n,atPoint_mem A h x n,hbad⟩⟩
  exact hne (hx.trans hy.symm)

def LexBefore (f g : ℕ → QNode P) : Prop :=
  ∃ n : ℕ, (∀ k<n, f k=g k) ∧
    ∀ b∈(f n).cell, ∀ c∈(g n).cell, b<c

/-- The order of realized points is exactly the lexicographic
order of their distinct branches. -/
theorem point_order_iff (A : Set ℝ) (h : Levels A P) (x y : A) :
    x.val<y.val ↔ LexBefore (atPoint A h x) (atPoint A h y) := by
  classical
  constructor
  · intro hxy
    obtain ⟨t,ht,hu⟩ := point_separated A h x y hxy.ne
    have hex : ∃ n, atPoint A h x n≠atPoint A h y n := by
      refine ⟨t.level,?_⟩
      intro he
      have hxt := atPoint_eq A h x t ht
      exact hu (hxt ▸ (he.symm ▸ atPoint_mem A h y t.level))
    let n := Nat.find hex
    have hne := Nat.find_spec hex
    have hcne : (atPoint A h x n).cell≠(atPoint A h y n).cell :=
      fun he => hne (ext_node rfl he)
    exact ⟨n,fun k hk => by
      by_contra hbad
      exact Nat.find_min hex hk hbad,
      h.order n _ (atPoint A h x n).cell_mem _ (atPoint A h y n).cell_mem hcne
        _ (atPoint_mem A h x n) _ (atPoint_mem A h y n) hxy⟩
  · rintro ⟨n,_,hord⟩
    exact hord x.val (atPoint_mem A h x n) y.val (atPoint_mem A h y n)

theorem strict_level (A : Set ℝ) (h : Levels A P) {t u : QNode P}
    (htu : t<u) : t.level < u.level := by
  apply lt_of_le_of_ne htu.le.1
  intro he
  obtain ⟨x,hx,_⟩ := cell_nonempty A h u
  exact htu.ne (same_level A h he (htu.le.2 hx) hx)

theorem treeLike (A : Set ℝ) (h : Levels A P) : TreeLike (QNode P) := by
  intro t a b ha hb
  obtain ⟨x,hx,hxA⟩ := cell_nonempty A h t
  exact common_point_compatible A h ⟨x,hxA⟩ (ha.2 hx) (hb.2 hx)

def Left (t u : QNode P) : Prop :=
  ∀ b∈t.cell, ∀ c∈u.cell, b<c

theorem sibling_level (A : Set ℝ) (h : Levels A P) {t u : QNode P}
    (hs : Sibling t u) : t.level=u.level := by
  by_contra hn
  rcases lt_or_gt_of_ne hn with hlt | hlt
  · obtain ⟨v,⟨hv,hle⟩,_⟩ := ancestor_unique A h u t.level hlt.le
    have hvu : v<u := lt_of_le_of_ne hle (fun he => hlt.ne (hv.symm.trans (congrArg level he)))
    have hvt := (hs.2 v).mpr hvu
    have hh := strict_level A h hvt
    omega
  · obtain ⟨v,⟨hv,hle⟩,_⟩ := ancestor_unique A h t u.level hlt.le
    have hvt : v<t := lt_of_le_of_ne hle (fun he => hlt.ne (hv.symm.trans (congrArg level he)))
    have hvu := (hs.2 v).mp hvt
    have hh := strict_level A h hvu
    omega

theorem left_asymm (A : Set ℝ) (h : Levels A P) (t u : QNode P)
    (htu : Left t u) : ¬ Left u t := by
  intro hut
  obtain ⟨x,hx,_⟩ := cell_nonempty A h t
  obtain ⟨y,hy,_⟩ := cell_nonempty A h u
  exact (not_lt_of_ge (htu x hx y hy).le) (hut y hy x hx)

theorem left_trans (A : Set ℝ) (h : Levels A P) (a b c : QNode P)
    (hab : Left a b) (hbc : Left b c) : Left a c := by
  obtain ⟨z,hz,_⟩ := cell_nonempty A h b
  exact fun x hx y hy => (hab x hx z hz).trans (hbc z hz y hy)

theorem siblings_left_total (A : Set ℝ) (h : Levels A P) (t u : QNode P)
    (hs : Sibling t u) : Left t u ∨ Left u t := by
  have hl := sibling_level A h hs
  have hne : t.cell ≠ u.cell := fun he => hs.1 (ext_node hl he)
  have hu : u.cell∈P t.level := hl.symm ▸ u.cell_mem
  have hd := h.disj t.level t.cell_mem hu hne
  obtain ⟨x,hx,_⟩ := cell_nonempty A h t
  obtain ⟨y,hy,_⟩ := cell_nonempty A h u
  have hxy : x≠y := fun he => Set.disjoint_left.mp hd hx (he.symm ▸ hy)
  rcases lt_or_gt_of_ne hxy with hlt | hlt
  · exact Or.inl (h.order _ _ t.cell_mem _ hu hne x hx y hy hlt)
  · exact Or.inr (h.order _ _ hu _ t.cell_mem hne.symm y hy x hx hlt)
noncomputable def pointBranch (A : Set ℝ) (h : Levels A P) (x : A) :
    {M : Set (QNode P) // MaxChain M} :=
  ⟨{t | x.val∈t.cell},point_maximal A h x⟩

theorem pointBranch_bijective (A : Set ℝ) (hne : A.Nonempty) (h : Levels A P) :
    Function.Bijective (pointBranch A h) := by
  constructor
  · intro x y he
    apply Subtype.ext
    by_contra hn
    obtain ⟨t,ht,hu⟩ := point_separated A h x y hn
    exact hu (show t∈(pointBranch A h y).val from
      congrArg Subtype.val he ▸ (show t∈(pointBranch A h x).val from ht))
  · intro M
    obtain ⟨x,hx,he⟩ := maximal_realized A hne h M.val M.property
    refine ⟨⟨x,hx⟩,Subtype.ext ?_⟩
    ext t
    exact he t

theorem first_difference_siblings (A : Set ℝ) (h : Levels A P) (x y : A)
    (n : ℕ) (hne : atPoint A h x n ≠ atPoint A h y n)
    (he : ∀ k<n, atPoint A h x k=atPoint A h y k) :
    Sibling (atPoint A h x n) (atPoint A h y n) := by
  refine ⟨hne,fun t => ⟨?_,?_⟩⟩
  · intro ht
    have hl : t.level < n := strict_level A h ht
    have hx : x.val∈t.cell := ht.le.2 (atPoint_mem A h x n)
    have et := atPoint_eq A h x t hx
    have et' : t=atPoint A h y t.level := et.symm.trans (he _ hl)
    apply lt_of_le_of_ne
    · rw [et']
      exact atPoint_mono A h y hl.le
    · intro hh
      have hl' := congrArg level hh
      change t.level=n at hl'
      omega
  · intro ht
    have hl : t.level < n := strict_level A h ht
    have hy : y.val∈t.cell := ht.le.2 (atPoint_mem A h y n)
    have et := atPoint_eq A h y t hy
    have et' : t=atPoint A h x t.level := et.symm.trans (he _ hl).symm
    apply lt_of_le_of_ne
    · rw [et']
      exact atPoint_mono A h x hl.le
    · intro hh
      have hl' := congrArg level hh
      change t.level=n at hl'
      omega

theorem pointBranch_order (A : Set ℝ) (h : Levels A P) (x y : A) :
    x.val<y.val ↔ BranchLex Left (pointBranch A h x).val (pointBranch A h y).val := by
  constructor
  · intro hxy
    obtain ⟨n,he,hl⟩ := (point_order_iff A h x y).mp hxy
    have hne : atPoint A h x n ≠ atPoint A h y n := by
      intro h'
      have hy : y.val∈(atPoint A h x n).cell := h'.symm ▸ atPoint_mem A h y n
      exact (lt_irrefl y.val) (hl y.val hy y.val (atPoint_mem A h y n))
    exact ⟨atPoint A h x n,atPoint_mem A h x n,atPoint A h y n,atPoint_mem A h y n,
      first_difference_siblings A h x y n hne he,hl⟩
  · rintro ⟨t,ht,u,hu,_,hle⟩
    exact hle x.val ht y.val hu

theorem scheme_ordered_representation (A : Set ℝ) (hne : A.Nonempty) (h : Levels A P) :
    OrderedRepresentation A (QNode P) Left := by
  classical
  refine ⟨⟨?_,treeLike A h,left_asymm A h,siblings_left_total A h,left_trans A h⟩,?_⟩
  · exact (InvImage.wf level Nat.lt_wfRel.wf).mono (fun _ _ ht => strict_level A h ht)
  · exact ⟨Equiv.ofBijective (pointBranch A h) (pointBranch_bijective A hne h),
      pointBranch_order A h⟩

end QNode

variable {A : Set ℝ}

def Exact (q : ℕ → A → ℝ) : Prop :=
  ∀ v : ℕ → ℝ, (∀ n : ℕ, ∃ x : A, ∀ k ≤ n, q k x = v k) →
    ∃! x : A, ∀ k, q k x = v k

def Omits (q : A → ℝ) : Prop :=
  ¬ ∃ g : A → A, StrictMono (q ∘ g)

def part (q : ℕ → A → ℝ) (n : ℕ) (x : A) : Set ℝ :=
  {r | ∃ hr : r ∈ A, ∀ k ≤ n, q k ⟨r,hr⟩ = q k x}

theorem selfPart (q : ℕ → A → ℝ) (n : ℕ) (x : A) : x.val ∈ part q n x :=
  ⟨x.property,fun _ _ => rfl⟩

theorem eqPart {q : ℕ → A → ℝ} {n : ℕ} {x y : A} (h : ∀ k ≤ n, q k x = q k y) :
    part q n x = part q n y := by
  ext r
  exact ⟨fun ⟨hr,hx⟩ => ⟨hr,fun k hk => (hx k hk).trans (h k hk)⟩,
    fun ⟨hr,hy⟩ => ⟨hr,fun k hk => (hy k hk).trans (h k hk).symm⟩⟩

theorem recoverOrder {q : A → ℝ} (h : Monotone q)
    {x y : A} (hlt : q x < q y) : x < y :=
  lt_of_not_ge fun he => (not_le_of_gt hlt) (h he)

theorem levels {q : ℕ → A → ℝ} (hm : ∀ n, Monotone (q n)) (he : Exact q) :
    Levels A (fun n => range (part q n)) := by
  constructor
  · rintro n _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ hn
    apply disjoint_left.mpr
    rintro r ⟨_,hx⟩ ⟨_,hy⟩
    exact hn (eqPart fun k hk => (hx k hk).symm.trans (hy k hk))
  · exact fun n x hx => ⟨_,mem_range_self (f := part q n) ⟨x,hx⟩,selfPart _ _ _⟩
  · rintro n _ ⟨x,rfl⟩
    exact ⟨x.val,selfPart _ _ _,x.property⟩
  · rintro n _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ hn a ⟨ha,ea⟩ b ⟨hb,eb⟩ hab c ⟨hc,ec⟩ d ⟨hd,ed⟩
    have hex : ∃ k ≤ n, q k x ≠ q k y := by
      by_contra! h
      exact hn (eqPart h)
    obtain ⟨k,hk,hne⟩ := hex
    have hl : q k x < q k y := lt_of_le_of_ne (by
      rw [← ea k hk,← eb k hk]
      exact hm k (show (⟨a,ha⟩ : A) ≤ ⟨b,hb⟩ from hab.le)) hne
    rw [← ec k hk,← ed k hk] at hl
    exact recoverOrder (hm k) hl
  · rintro n _ ⟨x,rfl⟩
    exact ⟨_,mem_range_self (f := part q n) x,fun _ ⟨hr,h⟩ =>
      ⟨hr,fun k hk => h k (Nat.le_succ_of_le hk)⟩⟩
  · intro f hf hs
    choose x hx using hf
    have hi := antitone_nat_of_succ_le (f := f) hs
    let v := fun k => q k (x k)
    have hv (n k : ℕ) (hk : k ≤ n) : q k (x n) = v k := by
      have hh : (x n).val ∈ f n := hx n ▸ selfPart q n (x n)
      have ht : (x n).val ∈ f k := hi hk hh
      rw [← hx k] at ht
      exact ht.choose_spec k le_rfl
    obtain ⟨z,hz,hu⟩ := he v (fun n => ⟨x n,hv n⟩)
    refine ⟨z.val,⟨z.property,fun n => ?_⟩,?_⟩
    · rw [← hx n]
      exact ⟨z.property,fun k hk => (hz k).trans (hv n k hk).symm⟩
    · rintro r ⟨hr,h⟩
      apply congrArg Subtype.val (hu ⟨r,hr⟩ ?_)
      intro k
      have h' := h k
      rw [← hx k] at h'
      exact h'.choose_spec k le_rfl

open QNode

theorem omitSiblings {q : ℕ → A → ℝ} (hne : A.Nonempty)
    (hm : ∀ n, Monotone (q n)) (he : Exact q) (ho : ∀ n, Omits (q n)) :
    NoSiblingCopy A (QNode.Left (P := fun n => range (part q n))) := by
  classical
  rintro ⟨g,_,hs,hl⟩
  obtain ⟨a,ha⟩ := hne
  let n := (g ⟨a,ha⟩).level
  have h := levels hm he
  have lev (x : A) : (g x).level = n := by
    by_cases hx : x = ⟨a,ha⟩
    · rw [hx]
    exact sibling_level _ h (hs x _ hx)
  have mem (x : A) : ∃ z : A, part q n z = (g x).cell := by
    rw [← lev x]
    exact (g x).cell_mem
  choose z hz using mem
  have hz' (x : A) : (z x).val ∈ (g x).cell := by rw [← hz]; exact selfPart _ _ _
  apply ho n
  refine ⟨z,fun x y hxy => ?_⟩
  have lt : z x < z y := (hl x y).mp hxy _ (hz' x) _ (hz' y)
  apply lt_of_le_of_ne (hm n lt.le)
  intro eq
  apply (hs x y hxy.ne).1
  apply ext_node ((lev x).trans (lev y).symm)
  rw [← hz,← hz]
  apply eqPart
  intro k hk
  rcases hk.eq_or_lt with rfl | hk'
  · exact eq
  let t := atPoint A h (z x) k
  have hlt : t < g x := by
    have step : k < (g x).level := by rw [lev]; exact hk'
    have hx := atPoint_mono A h (z x) step.le
    rw [atPoint_eq A h (z x) (g x) (hz' x)] at hx
    exact lt_of_le_of_ne hx (fun e => step.ne (congrArg level e))
  have hyt := ((hs x y hxy.ne).2 t).mp hlt
  have hx : (z x).val ∈ t.cell := atPoint_mem A h _ _
  have hy : (z y).val ∈ t.cell := hyt.le.2 (hz' y)
  obtain ⟨w,hw⟩ := t.cell_mem
  rw [← hw] at hx hy
  exact (hx.choose_spec k le_rfl).trans (hy.choose_spec k le_rfl).symm

theorem P28_of_quotients (hne : A.Nonempty) (q : ℕ → A → ℝ)
    (hm : ∀ n, Monotone (q n)) (he : Exact q) (ho : ∀ n, Omits (q n)) :
    ∃ (I : Type) (_ : PartialOrder I) (L : I → I → Prop),
      OrderedRepresentation A I L ∧ NoSiblingCopy A L :=
  ⟨_,inferInstance,_,scheme_ordered_representation A hne (levels hm he),
    omitSiblings hne hm he ho⟩

#print axioms recoverOrder
#print axioms levels
#print axioms omitSiblings
#print axioms P28_of_quotients

section Necessity
variable {I : Type} [PartialOrder I] (f : A ≃ {M : Set I // MaxChain M})

/-- The first reading selects a convex block. Its value fixes which second
    coordinate identifies a whole branch cylinder for the requested test. -/
def TwoRead (q : ℕ → A → ℝ) : Prop :=
  ∀ n, ∃ i, ∀ x : A, ∃ j, ∀ y : A, q i y = q i x →
    ∃ t : I, (∀ z : A, q i z = q i x → q j z = q j y → t ∈ (f z).val) ∧
      ∀ z : A, t ∈ (f z).val → q n z = q n y

theorem forceCompatible (M : Set I)
    (hm : ∀ i ∈ M, ∀ j ∈ M, i ≤ j ∨ j ≤ i) (a b : I)
    (ha : a ∈ M) (hb : b ∈ M) : a ≤ b ∨ b ≤ a := hm a ha b hb

theorem exactOfTwoRead (q : ℕ → A → ℝ) (read : TwoRead f q)
    (sep : ∀ x y : A, (∀ n, q n x = q n y) → x = y) : Exact q := by
  classical
  intro v hv
  choose a ha using hv
  let S := {t : I | ∃ N : ℕ, ∀ m ≥ N, t ∈ (f (a m)).val}
  have chain : ∀ t ∈ S, ∀ u ∈ S, Compatible t u := by
    rintro t ⟨k,hk⟩ u ⟨l,hl⟩
    exact forceCompatible _ (f (a (max k l))).property.1 _ _
      (hk _ (le_max_left _ _)) (hl _ (le_max_right _ _))
  obtain ⟨M,hM,hs⟩ := CountableFrontier.chain_extend S chain
  obtain ⟨b,hb⟩ := f.surjective ⟨M,hM⟩
  have realB (n : ℕ) : q n b = v n := by
    obtain ⟨i,hi⟩ := read n
    obtain ⟨j,hj⟩ := hi (a i)
    let N := max n (max i j)
    have ei (m : ℕ) (h : i ≤ m) : q i (a m) = q i (a i) :=
      (ha m i h).trans (ha i i le_rfl).symm
    have il : i ≤ N := le_trans (le_max_left _ _) (le_max_right _ _)
    have jl : j ≤ N := le_trans (le_max_right _ _) (le_max_right _ _)
    obtain ⟨t,ht,ht'⟩ := hj (a N) (ei N il)
    have hts : t ∈ S := ⟨N,fun m hm => ht _ (ei m (il.trans hm))
      ((ha m j (jl.trans hm)).trans (ha N j jl).symm)⟩
    exact (ht' b (by rw [hb]; exact hs hts)).trans (ha N n (le_max_left _ _))
  exact ⟨b,realB,fun c hc => sep c b (fun n => (hc n).trans (realB n).symm)⟩

end Necessity

#print axioms forceCompatible
#print axioms exactOfTwoRead
end QuotientBridge

namespace QuotientBridge
variable {A : Set ℝ}

theorem countJoint {X : Type} {f g : X → ℝ} (hf : (range f).Countable)
    (hg : (range g).Countable) : (range f ×ˢ range g).Countable :=
  Set.Countable.prod hf hg

theorem countLabels {X : Type} {s : Set X} (hs : s.Countable)
    (rep : X → Set ℝ) : (rep '' s).Countable :=
  Set.Countable.image hs rep

theorem countParts (q : ℕ → A → ℝ) (hc : ∀ n, (range (q n)).Countable) (n : ℕ) :
    (range (part q n)).Countable := by
  letI (i : Fin (n+1)) : Countable (range (q i.val)) := (hc i.val).to_subtype
  let R := (i : Fin (n+1)) → range (q i.val)
  let rep (r : R) : Set ℝ := {x | ∃ hx : x ∈ A, ∀ i : Fin (n+1), q i.val ⟨x,hx⟩ = (r i).val}
  apply (countLabels (Set.to_countable (Set.univ : Set R)) rep).mono
  rintro _ ⟨x,rfl⟩
  refine ⟨fun i => ⟨q i.val x,mem_range_self x⟩,mem_univ _,?_⟩
  ext y
  exact ⟨fun ⟨h,e⟩ => ⟨h,fun k hk => e ⟨k,Nat.lt_succ_of_le hk⟩⟩,
    fun ⟨h,e⟩ => ⟨h,fun i => e i.val (Nat.le_of_lt_succ i.isLt)⟩⟩

theorem backToP29 (hne : A.Nonempty) (q : ℕ → A → ℝ)
    (hm : ∀ n, Monotone (q n)) (he : Exact q) (hc : ∀ n, (range (q n)).Countable) :
    ∃ D ⊆ A, D.Countable ∧ IsGδ (A \ D) := by
  let P := fun n => range (part q n)
  letI (n : ℕ) : Countable (P n) := (countParts q hc n).to_subtype
  let g : QNode P → Σ n : ℕ, P n := fun t => ⟨t.level,⟨t.cell,t.cell_mem⟩⟩
  have hg : Function.Injective g := by
    intro t u h
    apply Subtype.ext
    exact congrArg (fun z : Σ n : ℕ, P n => (z.1,z.2.val)) h
  exact (P29_ordered_tree_iff A hne).mp
    ⟨QNode P,inferInstance,hg.countable,_,QNode.scheme_ordered_representation A hne (levels hm he)⟩

#print axioms countJoint
#print axioms countLabels
#print axioms countParts
#print axioms backToP29
#print axioms BranchCategory.CountableFrontier.P28_countable_classification
end QuotientBridge
