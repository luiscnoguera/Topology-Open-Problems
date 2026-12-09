import P1004

/-! Quantitative finite-union bound, extracted from the P1004 rank scheduler.
This gives an upper bound, not an optimality result for Satkiewicz §3.5. -/
namespace OrdinalUnion
open P1004
set_option autoImplicit false
set_option warningAsError true
universe u

section Covers
variable {X : Type u} [MetricSpace X]

def GoodOn (A : Set X) (s : Finset ℕ) : Prop :=
  ∃ F : ℕ → Set (Set X),
    (∀ r ∈ s, BoundedFamily (F r)) ∧
    (∀ r ∈ s, SeparatedFamily (r : ℝ) (F r)) ∧
    (∀ x ∈ A, ∃ r ∈ s, ∃ U ∈ F r, x ∈ U)

theorem goodOn_of_good (A : Set X) (s : Finset ℕ)
    (h : Good A s) : GoodOn A s := by
  obtain ⟨F, hb, hs, hc⟩ := h
  let G : ℕ → Set (Set X) := fun r =>
    {U | ∃ V ∈ F r, U = Subtype.val '' V}
  refine ⟨G, ?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨D, hD⟩ := hb r hr
    refine ⟨D, ?_⟩
    intro U hU x hx y hy
    obtain ⟨V, hV, rfl⟩ := hU
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb', rfl⟩ := hy
    exact hD V hV a ha b hb'
  · intro r hr U hU V hV hne x hx y hy
    obtain ⟨P, hP, rfl⟩ := hU
    obtain ⟨Q, hQ, rfl⟩ := hV
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb', rfl⟩ := hy
    have hpq : P ≠ Q := fun h => hne (congrArg (fun T : Set A => Subtype.val '' T) h)
    exact hs r hr P hP Q hQ hpq a ha b hb'
  · intro x hx
    obtain ⟨r, hr, V, hV, hxV⟩ := hc ⟨x, hx⟩
    exact ⟨r, hr, Subtype.val '' V, ⟨V, hV, rfl⟩, ⟨⟨x, hx⟩, hxV, rfl⟩⟩

theorem union_cover (A B : Set X) (hAB : A ∪ B = Set.univ)
    (a b : Finset ℕ) (hd : Disjoint a b)
    (ha : Good A a) (hb : Good B b) :
    Good X (a ∪ b) := by
  classical
  obtain ⟨F, hFb, hFs, hFc⟩ := goodOn_of_good A a ha
  obtain ⟨G, hGb, hGs, hGc⟩ := goodOn_of_good B b hb
  refine ⟨fun r => if r ∈ a then F r else G r, ?_, ?_, ?_⟩
  · intro r hr
    by_cases h : r ∈ a
    · simpa only [if_pos h] using hFb r h
    · have h' : r ∈ b := (Finset.mem_union.mp hr).resolve_left h
      simpa only [if_neg h] using hGb r h'
  · intro r hr
    by_cases h : r ∈ a
    · simpa only [if_pos h] using hFs r h
    · have h' : r ∈ b := (Finset.mem_union.mp hr).resolve_left h
      simpa only [if_neg h] using hGs r h'
  · intro x
    have hx : x ∈ A ∪ B := by rw [hAB]; exact Set.mem_univ x
    rcases hx with hx | hx
    · obtain ⟨r, hr, U, hU, hxu⟩ := hFc x hx
      exact ⟨r, Finset.mem_union_left _ hr, U, by simpa only [if_pos hr] using hU, hxu⟩
    · obtain ⟨r, hr, U, hU, hxu⟩ := hGc x hx
      have hn : r ∉ a := fun h => Finset.disjoint_left.mp hd h hr
      exact ⟨r, Finset.mem_union_right _ hr, U, by simpa only [if_neg hn] using hU, hxu⟩

end Covers

section Rank
variable {X : Type u} [MetricSpace X]

/-- Two consecutive covering tasks: first A, then B.
Unlike the product scheduler, the outer task is completed only once. -/
theorem union_root_bound (A B : Set X) (hAB : A ∪ B = Set.univ)
    (hA : Acc (Edge A) (∅ : Finset ℕ))
    (hB : Acc (Edge B) (∅ : Finset ℕ)) :
    ∃ h : Acc (Edge X) (∅ : Finset ℕ),
      h.rank ≤ hB.rank + 1 + hA.rank := by
  classical
  let wa := wf_of_root A hA
  let wb := wf_of_root B hB
  let base : Ordinal.{0} := hB.rank + 1
  let W : Finset ℕ → Ordinal.{0} → Prop := fun s p =>
    p = base + rank wa s ∨
    ∃ a b : Finset ℕ, a ∪ b = s ∧ Disjoint a b ∧ Good A a ∧ p = rank wb b
  have hs : ∀ s p, W s p → ∀ t, Edge X t s →
      ∃ q, q < p ∧ W t q := by
    intro s p hp t ht
    obtain ⟨r, hr, rfl, hbad⟩ := ht
    rcases hp with hp | ⟨a, b, hab, hd, hga, hp⟩
    · by_cases hg : Good A (insert r s)
      · refine ⟨hB.rank, ?_, Or.inr ⟨insert r s, ∅, by simp, by simp, hg, rfl⟩⟩
        rw [hp]
        have hlt : hB.rank < base := by
          change hB.rank < Order.succ hB.rank
          exact Order.lt_succ _
        exact hlt.trans_le (Ordinal.le_add_right _ _)
      · refine ⟨base + rank wa (insert r s), ?_, Or.inl rfl⟩
        rw [hp]
        exact add_lt_add_left (rank_strict wa ⟨r, hr, rfl, hg⟩) _
    · have hra : r ∉ a := fun h => hr (hab ▸ Finset.mem_union_left b h)
      have hrb : r ∉ b := fun h => hr (hab ▸ Finset.mem_union_right a h)
      have hu : a ∪ insert r b = insert r s := by
        rw [← hab]
        ext q
        simp [or_assoc, or_left_comm, or_comm]
      have hd' : Disjoint a (insert r b) := by
        apply Finset.disjoint_left.mpr
        intro q hqa hqb
        rcases Finset.mem_insert.mp hqb with he | hqb
        · subst q
          exact hra hqa
        · exact Finset.disjoint_left.mp hd hqa hqb
      have hgb : ¬ Good B (insert r b) := by
        intro hg
        apply hbad
        rw [← hu]
        exact union_cover A B hAB a (insert r b) hd' hga hg
      refine ⟨rank wb (insert r b), ?_, Or.inr ⟨a, insert r b, hu, hd', hga, rfl⟩⟩
      rw [hp]
      exact rank_strict wb ⟨r, hrb, rfl, hgb⟩
  exact acc_rank_budget W hs _ ∅ (Or.inl rfl)

/-- Explicit upper bound in Radul's derivative convention. -/
theorem union_radul_bound (A B : Set X) (hAB : A ∪ B = Set.univ)
    (alpha beta : Ordinal.{0})
    (hA : RadulLE A ∅ alpha) (hB : RadulLE B ∅ beta) :
    RadulLE X ∅ (beta + 1 + alpha) := by
  obtain ⟨ha, hla⟩ := acc_of_radul A hA
  obtain ⟨hb, hlb⟩ := acc_of_radul B hB
  obtain ⟨h, hle⟩ := union_root_bound A B hAB ha hb
  apply radul_of_acc X h
  exact hle.trans ((add_le_add_right (add_le_add_right hlb 1) ha.rank).trans
    (add_le_add_left hla (beta + 1)))

theorem union_radul_symmetric (A B : Set X) (hAB : A ∪ B = Set.univ)
    (alpha beta : Ordinal.{0})
    (hA : RadulLE A ∅ alpha) (hB : RadulLE B ∅ beta) :
    RadulLE X ∅ (min (beta + 1 + alpha) (alpha + 1 + beta)) := by
  by_cases h : beta + 1 + alpha ≤ alpha + 1 + beta
  · rw [min_eq_left h]
    exact union_radul_bound A B hAB alpha beta hA hB
  · rw [min_eq_right (le_of_not_ge h)]
    exact union_radul_bound B A (by simpa only [Set.union_comm] using hAB) beta alpha hB hA

end Rank

#print axioms goodOn_of_good
#print axioms union_cover
#print axioms union_root_bound
#print axioms union_radul_symmetric
end OrdinalUnion


namespace OrdinalUnion
open P1004
section Saturation
variable {X : Type u} [MetricSpace X]

def Near (r : ℝ) (A B : Set X) : Prop :=
  ∃ x ∈ A, ∃ y ∈ B, dist x y < r

/-- Absorb a small-mesh r-separated family into a more widely separated
family. The scale inflation depends only on the first family's mesh. -/
theorem saturate_family (F G : Set (Set X)) (r D : ℝ)
    (hr : 0 ≤ r) (hD : 0 ≤ D)
    (hb : ∀ U ∈ F, ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ D)
    (hf : SeparatedFamily r F) (hg : SeparatedFamily (2*r+D) G)
    (hgb : BoundedFamily G) :
    ∃ H : Set (Set X), BoundedFamily H ∧ SeparatedFamily r H ∧
      ∀ x : X, ((∃ U ∈ F, x ∈ U) ∨ (∃ V ∈ G, x ∈ V)) →
        ∃ W ∈ H, x ∈ W := by
  classical
  let S (U : Set X) : Set X :=
    {x | x ∈ U ∨ ∃ V ∈ F, Near r V U ∧ x ∈ V}
  let H : Set (Set X) :=
    {W | (∃ U ∈ G, W = S U) ∨ (W ∈ F ∧ ∀ U ∈ G, ¬ Near r W U)}
  have uniqueNear {A U V : Set X} (ha : A ∈ F) (hu : U ∈ G) (hv : V ∈ G)
      (h1 : Near r A U) (h2 : Near r A V) : U = V := by
    by_contra hne
    obtain ⟨a, ha', x, hx, hax⟩ := h1
    obtain ⟨b, hb', y, hy, hby⟩ := h2
    have hsep := hg U hu V hv hne x hx y hy
    have hd := hb A ha a ha' b hb'
    have ht1 := dist_triangle x a y
    have ht2 := dist_triangle a b y
    rw [dist_comm x a] at ht1
    linarith
  have sepG {U V : Set X} (hu : U ∈ G) (hv : V ∈ G) (hne : U ≠ V)
      {x y : X} (hx : x ∈ S U) (hy : y ∈ S V) : r ≤ dist x y := by
    change x ∈ U ∨ ∃ A ∈ F, Near r A U ∧ x ∈ A at hx
    change y ∈ V ∨ ∃ B ∈ F, Near r B V ∧ y ∈ B at hy
    rcases hx with hx | ⟨A, ha, hnearA, hx⟩
    · rcases hy with hy | ⟨B, hb', hnearB, hy⟩
      · have h := hg U hu V hv hne x hx y hy
        linarith
      · by_contra h
        have hlt := lt_of_not_ge h
        have hnear : Near r B U := ⟨y, hy, x, hx, by simpa only [dist_comm y x] using hlt⟩
        exact hne (uniqueNear hb' hu hv hnear hnearB)
    · rcases hy with hy | ⟨B, hb', hnearB, hy⟩
      · by_contra h
        exact hne (uniqueNear ha hu hv hnearA ⟨x, hx, y, hy, lt_of_not_ge h⟩)
      · have hab : A ≠ B := by
          intro h
          subst B
          exact hne (uniqueNear ha hu hv hnearA hnearB)
        exact hf A ha B hb' hab x hx y hy
  have sepIso {U A : Set X} (hu : U ∈ G) (ha : A ∈ F)
      (hiso : ∀ V ∈ G, ¬ Near r A V)
      {x y : X} (hx : x ∈ S U) (hy : y ∈ A) : r ≤ dist x y := by
    change x ∈ U ∨ ∃ B ∈ F, Near r B U ∧ x ∈ B at hx
    rcases hx with hx | ⟨B, hb', hnear, hx⟩
    · by_contra h
      exact hiso U hu ⟨y, hy, x, hx, by simpa only [dist_comm y x] using lt_of_not_ge h⟩
    · have hne : B ≠ A := by
        intro h
        subst B
        exact hiso U hu hnear
      exact hf B hb' A ha hne x hx y hy
  have close {U : Set X} {x : X} (hx : x ∈ S U) :
      ∃ y ∈ U, dist x y ≤ D+r := by
    change x ∈ U ∨ ∃ A ∈ F, Near r A U ∧ x ∈ A at hx
    rcases hx with hx | ⟨A, ha, hn, hx⟩
    · exact ⟨x, hx, by rw [dist_self]; linarith⟩
    · obtain ⟨a, ha', y, hy, hay⟩ := hn
      refine ⟨y, hy, ?_⟩
      have ht := dist_triangle x a y
      have hd := hb A ha x hx a ha'
      linarith
  obtain ⟨E, hE⟩ := hgb
  refine ⟨H, ?_, ?_, ?_⟩
  · refine ⟨max D (2*(D+r)+E), ?_⟩
    intro W hw x hx y hy
    rcases hw with ⟨U, hu, rfl⟩ | ⟨hw, _⟩
    · obtain ⟨a, ha, hxa⟩ := close hx
      obtain ⟨b, hb', hyb⟩ := close hy
      apply le_trans _ (le_max_right _ _)
      have ht1 := dist_triangle x a y
      have ht2 := dist_triangle a b y
      rw [dist_comm b y] at ht2
      have hd := hE U hu a ha b hb'
      linarith
    · exact (hb W hw x hx y hy).trans (le_max_left _ _)
  · intro W hw W' hw' hne x hx y hy
    rcases hw with ⟨U, hu, rfl⟩ | ⟨hw, hi⟩
    · rcases hw' with ⟨V, hv, rfl⟩ | ⟨hw', hi'⟩
      · exact sepG hu hv (fun h => hne (congrArg S h)) hx hy
      · exact sepIso hu hw' hi' hx hy
    · rcases hw' with ⟨V, hv, rfl⟩ | ⟨hw', _⟩
      · rw [dist_comm]
        exact sepIso hv hw hi hy hx
      · exact hf W hw W' hw' hne x hx y hy
  · intro x hx
    rcases hx with ⟨A, ha, hx⟩ | ⟨U, hu, hx⟩
    · by_cases h : ∃ U ∈ G, Near r A U
      · obtain ⟨U, hu, hn⟩ := h
        exact ⟨S U, Or.inl ⟨U, hu, rfl⟩, Or.inr ⟨A, ha, hn, hx⟩⟩
      · exact ⟨A, Or.inr ⟨ha, fun U hu hn => h ⟨U, hu, hn⟩⟩, hx⟩
    · exact ⟨S U, Or.inl ⟨U, hu, rfl⟩, Or.inl hx⟩

end Saturation

section ZeroUnion
variable {X : Type u} [MetricSpace X]

/-- Covers restrict to arbitrary metric subspaces without changing scales. -/
theorem good_restrict (B : Set X) (s : Finset ℕ) (h : Good X s) : Good B s := by
  obtain ⟨F, hb, hs, hc⟩ := h
  let G : ℕ → Set (Set B) := fun r => {V | ∃ U ∈ F r, V = Subtype.val ⁻¹' U}
  refine ⟨G, ?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨D, hD⟩ := hb r hr
    refine ⟨D, ?_⟩
    intro V hv x hx y hy
    obtain ⟨U, hu, rfl⟩ := hv
    exact hD U hu x.val hx y.val hy
  · intro r hr V hv W hw hne x hx y hy
    obtain ⟨U, hu, rfl⟩ := hv
    obtain ⟨T, ht, rfl⟩ := hw
    exact hs r hr U hu T ht (fun h => hne (congrArg (fun Z : Set X => Subtype.val ⁻¹' Z) h))
      x.val hx y.val hy
  · intro x
    obtain ⟨r, hr, U, hu, hx⟩ := hc x.val
    exact ⟨r, hr, Subtype.val ⁻¹' U, ⟨U, hu, rfl⟩, hx⟩

/-- The exact zero-dimensional case of the finite-union question. -/
theorem zero_union_bound (A B : Set X) (hAB : A ∪ B = Set.univ)
    (hzero : ∀ r : ℕ, Good A {r}) (beta : Ordinal.{0})
    (hB : RadulLE B ∅ beta) : RadulLE X ∅ beta := by
  classical
  have hex : ∀ r : ℕ, ∃ (F : Set (Set X)) (D : ℝ),
      0 ≤ D ∧ (∀ U ∈ F, ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ D) ∧
      SeparatedFamily (r : ℝ) F ∧ (∀ x ∈ A, ∃ U ∈ F, x ∈ U) := by
    intro r
    obtain ⟨F, hb, hs, hc⟩ := goodOn_of_good A {r} (hzero r)
    obtain ⟨D, hd⟩ := hb r (by simp)
    refine ⟨F r, max 0 D, le_max_left _ _, ?_, hs r (by simp), ?_⟩
    · intro U hu x hx y hy
      exact (hd U hu x hx y hy).trans (le_max_right _ _)
    · intro x hx
      obtain ⟨q, hq, U, hu, hxU⟩ := hc x hx
      have he : q = r := Finset.mem_singleton.mp hq
      subst q
      exact ⟨U, hu, hxU⟩
  choose F D hF using hex
  have hthreshold : ∀ r : ℕ, ∃ k : ℕ, 2*(r : ℝ)+D r ≤ (k : ℝ) := by
    intro r
    obtain ⟨k, hk⟩ := exists_nat_gt (2*(r : ℝ)+D r)
    exact ⟨k, hk.le⟩
  choose c hc using hthreshold
  have transfer (s : Finset ℕ) (g : ℕ → ℕ) (hn : s.Nonempty)
      (hg : ∀ r ∈ s, c r ≤ g r) (hgood : Good B (s.image g)) : Good X s := by
    obtain ⟨G, hb, hs, hcov⟩ := goodOn_of_good B (s.image g) hgood
    have hsat : ∀ r : ℕ, ∃ H : Set (Set X), r ∈ s →
        BoundedFamily H ∧ SeparatedFamily (r : ℝ) H ∧
        ∀ x : X, ((∃ U ∈ F r, x ∈ U) ∨ (∃ U ∈ G (g r), x ∈ U)) →
          ∃ U ∈ H, x ∈ U := by
      intro r
      by_cases hr : r ∈ s
      · have hgr : g r ∈ s.image g := Finset.mem_image.mpr ⟨r, hr, rfl⟩
        have hle : (c r : ℝ) ≤ (g r : ℝ) := by exact_mod_cast hg r hr
        have hsep : SeparatedFamily (2*(r : ℝ)+D r) (G (g r)) := by
          intro U hu V hv hne x hx y hy
          exact ((hc r).trans hle).trans (hs (g r) hgr U hu V hv hne x hx y hy)
        obtain ⟨H, hH⟩ := saturate_family (F r) (G (g r)) (r : ℝ) (D r)
          (by positivity) (hF r).1 (hF r).2.1 (hF r).2.2.1 hsep (hb (g r) hgr)
        exact ⟨H, fun _ => hH⟩
      · exact ⟨∅, fun h => (hr h).elim⟩
    choose H hH using hsat
    refine ⟨H, fun r hr => (hH r hr).1, fun r hr => (hH r hr).2.1, ?_⟩
    intro x
    have hx : x ∈ A ∪ B := by rw [hAB]; exact Set.mem_univ x
    rcases hx with hx | hx
    · obtain ⟨r, hr⟩ := hn
      obtain ⟨U, hu, hxU⟩ := (hF r).2.2.2 x hx
      obtain ⟨V, hv, hxV⟩ := (hH r hr).2.2 x (Or.inl ⟨U, hu, hxU⟩)
      exact ⟨r, hr, V, hv, hxV⟩
    · obtain ⟨q, hq, U, hu, hxU⟩ := hcov x hx
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨V, hv, hxV⟩ := (hH r hr).2.2 x (Or.inr ⟨U, hu, hxU⟩)
      exact ⟨r, hr, V, hv, hxV⟩
  let M : Finset ℕ → Finset ℕ → Prop := fun s t =>
    ∃ f : ℕ → ℕ, s.image f = t ∧ ∀ r ∈ s, c r ≤ f r
  have hsim : ∀ a b, M a b → ∀ a', Edge X a' a → ∃ b', Edge B b' b ∧ M a' b' := by
    intro s t hm s' he
    obtain ⟨f, rfl, hf⟩ := hm
    obtain ⟨r, hr, rfl, hbad⟩ := he
    let t := s.image f
    let q := max (c r) (t.sup id+1)
    let g : ℕ → ℕ := fun n => if n = r then q else f n
    have hq : q ∉ t := by
      intro h
      have hle : q ≤ t.sup id := Finset.le_sup (f := id) h
      have hl : t.sup id+1 ≤ q := le_max_right _ _
      omega
    have hgi : s.image g = s.image f := by
      apply Finset.image_congr
      intro n hn
      have hne : n ≠ r := fun h => hr (h ▸ hn)
      simp [g, hne]
    have hgr : g r = q := by simp [g]
    have hi : (insert r s).image g = insert q t := by
      rw [Finset.image_insert, hgr, hgi]
    have hdom : ∀ n ∈ insert r s, c n ≤ g n := by
      intro n hn
      rcases Finset.mem_insert.mp hn with rfl | hn
      · rw [hgr]
        exact le_max_left _ _
      · have hne : n ≠ r := fun h => hr (h ▸ hn)
        simpa [g, hne] using hf n hn
    refine ⟨insert q t, ⟨q, hq, rfl, ?_⟩, ⟨g, hi, hdom⟩⟩
    intro hgood
    apply hbad
    apply transfer (insert r s) g ⟨r, Finset.mem_insert_self _ _⟩ hdom
    rwa [hi]
  obtain ⟨hb, hbl⟩ := acc_of_radul B hB
  obtain ⟨hx, hxl⟩ := acc_rank_simulation M hsim ∅ hb ∅ ⟨id, by simp, by simp⟩
  exact radul_of_acc X hx beta (hxl.trans hbl)

/-- The equality is stated as equivalence of all ordinal upper bounds. -/
theorem zero_union_exact (A B : Set X) (hAB : A ∪ B = Set.univ)
    (hzero : ∀ r : ℕ, Good A {r}) (beta : Ordinal.{0}) :
    RadulLE X ∅ beta ↔ RadulLE B ∅ beta := by
  constructor
  · intro h
    obtain ⟨hx, hxl⟩ := acc_of_radul X h
    have hsim : ∀ a b : Finset ℕ, a = b → ∀ a', Edge B a' a →
        ∃ b', Edge X b' b ∧ a' = b' := by
      intro a b hab a' he
      subst b
      obtain ⟨r, hr, heq, hbad⟩ := he
      exact ⟨a', ⟨r, hr, heq, fun hg => hbad (good_restrict B a' hg)⟩, rfl⟩
    obtain ⟨hb, hbl⟩ := acc_rank_simulation (fun a b : Finset ℕ => a = b) hsim ∅ hx ∅ rfl
    exact radul_of_acc B hb beta (hbl.trans hxl)
  · exact zero_union_bound A B hAB hzero beta

/-- Radul rank zero entails the singleton feasibility hypothesis. -/
theorem zero_radul_singleton (A : Set X) (h : RadulLE A ∅ 0) :
    ∀ r : ℕ, Good A {r} := by
  intro r
  by_contra hbad
  have hz := (radul_zero_iff A ∅).mp h
  apply hz
  exact ⟨{r}, by simp, by simp, by simpa using hbad⟩

theorem zero_union_radul_exact (A B : Set X) (hAB : A ∪ B = Set.univ)
    (hzero : RadulLE A ∅ 0) (beta : Ordinal.{0}) :
    RadulLE X ∅ beta ↔ RadulLE B ∅ beta :=
  zero_union_exact A B hAB (zero_radul_singleton A hzero) beta

end ZeroUnion
#print axioms saturate_family
#print axioms zero_union_radul_exact
end OrdinalUnion


namespace OrdinalUnion
open P1004

section SharedScale
variable {X : Type u} [MetricSpace X]

/-- A completed cover of A can share its last scale k with a later cover of B.
The threshold for the shared scale is selected before the next B-scales arrive. -/
def SharedCertificate (_A B : Set X) (a : Finset ℕ) (k c : ℕ) : Prop :=
  ∀ (b : Finset ℕ) (g : ℕ → ℕ), k ∈ b → Disjoint a b →
    (∀ r ∈ b, r ≤ g r) → c ≤ g k →
    Good B (b.image g) → Good X (a ∪ b)

theorem shared_certificate (A B : Set X) (hAB : A ∪ B = Set.univ)
    (a : Finset ℕ) (k : ℕ) (ha : Good A (insert k a)) :
    ∃ c : ℕ, k ≤ c ∧ SharedCertificate A B a k c := by
  classical
  obtain ⟨F, hFb, hFs, hFc⟩ := goodOn_of_good A (insert k a) ha
  obtain ⟨D, hD⟩ := hFb k (Finset.mem_insert_self _ _)
  obtain ⟨m, hm⟩ := exists_nat_gt (2*(k : ℝ)+max 0 D)
  let c := max k m
  refine ⟨c, le_max_left _ _, ?_⟩
  intro b g hk hd hdom hc hb
  obtain ⟨G, hGb, hGs, hGc⟩ := goodOn_of_good B (b.image g) hb
  have hgk : g k ∈ b.image g := Finset.mem_image.mpr ⟨k, hk, rfl⟩
  have hsep : SeparatedFamily (2*(k : ℝ)+max 0 D) (G (g k)) := by
    have hmc : m ≤ g k := (le_max_right k m).trans hc
    have hle : (m : ℝ) ≤ (g k : ℝ) := by exact_mod_cast hmc
    intro U hU V hV hne x hx y hy
    exact hm.le.trans (hle.trans (hGs (g k) hgk U hU V hV hne x hx y hy))
  obtain ⟨H, hHb, hHs, hHc⟩ := saturate_family (F k) (G (g k)) (k : ℝ) (max 0 D)
    (by positivity) (le_max_left _ _)
    (fun U hU x hx y hy => (hD U hU x hx y hy).trans (le_max_right _ _))
    (hFs k (Finset.mem_insert_self _ _)) hsep (hGb (g k) hgk)
  let J : ℕ → Set (Set X) := fun r => if r = k then H else if r ∈ a then F r else G (g r)
  refine ⟨J, ?_, ?_, ?_⟩
  · intro r hr
    by_cases hrk : r = k
    · subst r
      simpa only [J, if_pos rfl] using hHb
    · by_cases hra : r ∈ a
      · simpa only [J, if_neg hrk, if_pos hra] using hFb r (Finset.mem_insert_of_mem hra)
      · have hrb := (Finset.mem_union.mp hr).resolve_left hra
        simpa only [J, if_neg hrk, if_neg hra] using hGb (g r) (Finset.mem_image.mpr ⟨r, hrb, rfl⟩)
  · intro r hr
    by_cases hrk : r = k
    · subst r
      simpa only [J, if_pos rfl] using hHs
    · by_cases hra : r ∈ a
      · simpa only [J, if_neg hrk, if_pos hra] using hFs r (Finset.mem_insert_of_mem hra)
      · have hrb := (Finset.mem_union.mp hr).resolve_left hra
        have hle : (r : ℝ) ≤ (g r : ℝ) := by exact_mod_cast hdom r hrb
        simp only [J, if_neg hrk, if_neg hra]
        intro U hU V hV hne x hx y hy
        exact hle.trans (hGs (g r) (Finset.mem_image.mpr ⟨r, hrb, rfl⟩)
          U hU V hV hne x hx y hy)
  · intro x
    have hx : x ∈ A ∪ B := by rw [hAB]; exact Set.mem_univ x
    rcases hx with hx | hx
    · obtain ⟨r, hr, U, hU, hxU⟩ := hFc x hx
      rcases Finset.mem_insert.mp hr with hrk | hra
      · subst r
        obtain ⟨V, hV, hxV⟩ := hHc x (Or.inl ⟨U, hU, hxU⟩)
        exact ⟨k, Finset.mem_union_right _ hk, V, by simpa only [J, if_pos rfl] using hV, hxV⟩
      · have hrk : r ≠ k := fun he => Finset.disjoint_left.mp hd hra (he.symm ▸ hk)
        exact ⟨r, Finset.mem_union_left _ hra, U, by simpa only [J, if_neg hrk, if_pos hra] using hU, hxU⟩
    · obtain ⟨q, hq, U, hU, hxU⟩ := hGc x hx
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hq
      by_cases hrk : r = k
      · subst r
        obtain ⟨V, hV, hxV⟩ := hHc x (Or.inr ⟨U, hU, hxU⟩)
        exact ⟨k, Finset.mem_union_right _ hk, V, by simpa only [J, if_pos rfl] using hV, hxV⟩
      · have hra : r ∉ a := fun ha => Finset.disjoint_left.mp hd ha hr
        exact ⟨r, Finset.mem_union_right _ hr, U, by simpa only [J, if_neg hrk, if_neg hra] using hU, hxU⟩

/-- Generic extension of a reindexing on finite scales: keep old images and
choose a new maximum meeting any specified threshold. -/
theorem extend_scale_map (b : Finset ℕ) (g : ℕ → ℕ) (r C : ℕ)
    (hr : r ∉ b) :
    ∃ q : ℕ, ∃ g' : ℕ → ℕ, q ∉ b.image g ∧ C ≤ q ∧ r ≤ q ∧
      g' r = q ∧ (∀ k ∈ b, g' k = g k) ∧
      (insert r b).image g' = insert q (b.image g) := by
  let q := max (max C r) ((b.image g).sup id + 1)
  let g' : ℕ → ℕ := fun k => if k = r then q else g k
  have hq : q ∉ b.image g := by
    intro h
    have hle : q ≤ (b.image g).sup id := Finset.le_sup (f := id) h
    have hlt : (b.image g).sup id + 1 ≤ q := le_max_right _ _
    omega
  have he (k : ℕ) (hk : k ∈ b) : g' k = g k := by
    have hne : k ≠ r := fun h => hr (h ▸ hk)
    simp [g', hne]
  have her : g' r = q := by simp [g']
  have him : b.image g' = b.image g := Finset.image_congr he
  refine ⟨q, g', hq, (le_max_left C r).trans (le_max_left _ _),
    (le_max_right C r).trans (le_max_left _ _), her, he, ?_⟩
  rw [Finset.image_insert, her, him]

/-- The shared-scale switch spends one B-edge immediately on closing A.
Unlike the disjoint-block scheduler, no extra ordinal successor is needed. -/
theorem shared_union_root_bound (A B : Set X)
    (shared : ∀ a k, Good A (insert k a) → ∃ c, k ≤ c ∧ SharedCertificate A B a k c)
    (hA : Acc (Edge A) (∅ : Finset ℕ))
    (hB : Acc (Edge B) (∅ : Finset ℕ)) :
    ∃ h : Acc (Edge X) (∅ : Finset ℕ), h.rank ≤ hB.rank + hA.rank := by
  classical
  let wa := wf_of_root A hA
  let wb := wf_of_root B hB
  let W : Finset ℕ → Ordinal.{0} → Prop := fun s p =>
    p = hB.rank + rank wa s ∨
      ∃ (a b : Finset ℕ) (k c : ℕ) (g : ℕ → ℕ),
        a ∪ b = s ∧ Disjoint a b ∧ k ∈ b ∧ SharedCertificate A B a k c ∧
        (∀ r ∈ b, r ≤ g r) ∧ c ≤ g k ∧ p = rank wb (b.image g)
  have hstep : ∀ s p, W s p → ∀ t, Edge X t s → ∃ q, q < p ∧ W t q := by
    intro s p hp t ht
    obtain ⟨r, hr, rfl, hbad⟩ := ht
    rcases hp with hp | ⟨a, b, k, c, g, hab, hd, hk, hcert, hdom, hc, hp⟩
    · by_cases hg : Good A (insert r s)
      · obtain ⟨c, hrc, hcert⟩ := shared s r hg
        have hdis : Disjoint s ({r} : Finset ℕ) := by simpa using hr
        have hu : s ∪ {r} = insert r s := by ext q; simp [or_comm]
        have hbadB : ¬ Good B {c} := by
          intro hgood
          apply hbad
          rw [← hu]
          apply hcert {r} (fun _ => c) (by simp) hdis
          · intro q hq
            have he : q = r := Finset.mem_singleton.mp hq
            simpa [he] using hrc
          · exact le_rfl
          · simpa using hgood
        have hlt : rank wb ({c} : Finset ℕ) < hB.rank := by
          exact rank_strict wb ⟨c, by simp, by simp, hbadB⟩
        refine ⟨rank wb {c}, ?_, Or.inr ⟨s, {r}, r, c, fun _ => c,
          hu, hdis, by simp, hcert, ?_, le_rfl, ?_⟩⟩
        · rw [hp]
          exact hlt.trans_le (Ordinal.le_add_right _ _)
        · intro q hq
          have he : q = r := Finset.mem_singleton.mp hq
          simpa [he] using hrc
        · simp
      · refine ⟨hB.rank + rank wa (insert r s), ?_, Or.inl rfl⟩
        rw [hp]
        exact add_lt_add_left (rank_strict wa ⟨r, hr, rfl, hg⟩) _
    · have hra : r ∉ a := fun h => hr (hab ▸ Finset.mem_union_left b h)
      have hrb : r ∉ b := fun h => hr (hab ▸ Finset.mem_union_right a h)
      obtain ⟨q, g', hq, _, hrq, hgr, he, him⟩ := extend_scale_map b g r r hrb
      have hu : a ∪ insert r b = insert r s := by
        rw [← hab]
        ext z
        simp [or_assoc, or_left_comm, or_comm]
      have hd' : Disjoint a (insert r b) := by
        apply Finset.disjoint_left.mpr
        intro z hz hz'
        rcases Finset.mem_insert.mp hz' with heq | hzb
        · subst z
          exact hra hz
        · exact Finset.disjoint_left.mp hd hz hzb
      have hdom' : ∀ z ∈ insert r b, z ≤ g' z := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · rwa [hgr]
        · rw [he z hz]
          exact hdom z hz
      have hc' : c ≤ g' k := by rwa [he k hk]
      have hbadB : ¬ Good B (insert q (b.image g)) := by
        intro hgood
        apply hbad
        rw [← hu]
        apply hcert (insert r b) g' (Finset.mem_insert_of_mem hk) hd' hdom' hc'
        rwa [him]
      refine ⟨rank wb (insert q (b.image g)), ?_,
        Or.inr ⟨a, insert r b, k, c, g', hu, hd', Finset.mem_insert_of_mem hk,
          hcert, hdom', hc', ?_⟩⟩
      · rw [hp]
        exact rank_strict wb ⟨q, hq, rfl, hbadB⟩
      · rw [him]
  exact acc_rank_budget W hstep _ ∅ (Or.inl rfl)

theorem shared_union_radul_bound (A B : Set X) (hAB : A ∪ B = Set.univ)
    (alpha beta : Ordinal.{0}) (hA : RadulLE A ∅ alpha) (hB : RadulLE B ∅ beta) :
    RadulLE X ∅ (beta + alpha) := by
  obtain ⟨ha, hla⟩ := acc_of_radul A hA
  obtain ⟨hb, hlb⟩ := acc_of_radul B hB
  obtain ⟨h, hle⟩ := shared_union_root_bound A B (shared_certificate A B hAB) ha hb
  exact radul_of_acc X h _ (hle.trans ((add_le_add_right hlb ha.rank).trans
    (add_le_add_left hla beta)))

theorem shared_union_symmetric (A B : Set X) (hAB : A ∪ B = Set.univ)
    (alpha beta : Ordinal.{0}) (hA : RadulLE A ∅ alpha) (hB : RadulLE B ∅ beta) :
    RadulLE X ∅ (min (beta + alpha) (alpha + beta)) := by
  by_cases h : beta + alpha ≤ alpha + beta
  · rw [min_eq_left h]
    exact shared_union_radul_bound A B hAB alpha beta hA hB
  · rw [min_eq_right (le_of_not_ge h)]
    exact shared_union_radul_bound B A (by simpa only [Set.union_comm] using hAB) beta alpha hB hA

end SharedScale
#print axioms shared_certificate
#print axioms extend_scale_map
#print axioms shared_union_root_bound
#print axioms shared_union_symmetric
end OrdinalUnion


namespace OrdinalUnion
open P1004
variable {X : Type u} [MetricSpace X]

/-- An infinite ordinal absorbs a finite ordinal on its left. Combined
with saturation this proves the exact union theorem for a finite-rank
piece and a transfinite-rank piece. -/
theorem finite_infinite_union_exact (A B : Set X) (hAB : A ∪ B = Set.univ)
    (n : ℕ) (beta : Ordinal.{0}) (hinf : Ordinal.omega0 ≤ beta)
    (hA : RadulLE A ∅ (n : Ordinal.{0})) :
    RadulLE X ∅ beta ↔ RadulLE B ∅ beta := by
  constructor
  · intro h
    obtain ⟨hx, hxl⟩ := acc_of_radul X h
    have hsim : ∀ a b : Finset ℕ, a = b → ∀ a', Edge B a' a →
        ∃ b', Edge X b' b ∧ a' = b' := by
      intro a b hab a' he
      subst b
      obtain ⟨r, hr, heq, hbad⟩ := he
      exact ⟨a', ⟨r, hr, heq, fun hg => hbad (good_restrict B a' hg)⟩, rfl⟩
    obtain ⟨hb, hbl⟩ := acc_rank_simulation (fun a b : Finset ℕ => a = b) hsim ∅ hx ∅ rfl
    exact radul_of_acc B hb beta (hbl.trans hxl)
  · intro hB
    have h := shared_union_radul_bound B A (by simpa only [Set.union_comm] using hAB)
      beta (n : Ordinal.{0}) hB hA
    rw [Ordinal.natCast_add_of_omega0_le hinf n] at h
    exact h

#print axioms finite_infinite_union_exact
end OrdinalUnion


namespace OrdinalUnion
open P1004
section OmegaUnion
variable {X : Type u} [MetricSpace X]

def OmegaCap (X : Type u) [MetricSpace X] : Prop :=
  ∀ r : ℕ, ∃ N : ℕ, ∀ s : Finset ℕ, r ∈ s → N < s.card → Good X s

theorem finite_rank_card_good (X : Type u) [MetricSpace X] (n : ℕ)
    (s t : Finset ℕ) (hst : s ⊆ t) (hn : s.card+n < t.card)
    (h : RadulLE X s (n : Ordinal.{0})) : Good X t := by
  induction n using Nat.strong_induction_on generalizing s t with
  | h n ih =>
    classical
    by_contra hbad
    have hex : ∃ r ∈ t, r ∉ s := by
      by_contra! hn'
      have hle := Finset.card_le_card (show t ⊆ s from hn')
      omega
    obtain ⟨r,hrt,hrs⟩ := hex
    have hsub : insert r s ⊆ t := Finset.insert_subset hrt hst
    have hbad' : ¬ Good X (insert r s) := fun hg => hbad (good_mono X hsub hg)
    have e : Edge X (insert r s) s := ⟨r,hrs,rfl,hbad'⟩
    cases h with
    | intro _ _ q hq hh =>
      have hlt := hq _ e
      obtain ⟨m,hm⟩ := Ordinal.lt_omega0.mp (hlt.trans (Ordinal.nat_lt_omega0 n))
      rw [hm] at hlt
      have hmn : m < n := by exact_mod_cast hlt
      have hc : (insert r s).card = s.card+1 := Finset.card_insert_of_not_mem hrs
      have hn' : (insert r s).card+m < t.card := by omega
      exact hbad (ih m hmn (insert r s) t hsub hn' (hm ▸ hh _ e))

theorem omega_cap_of_radul (h : RadulLE X ∅ Ordinal.omega0) : OmegaCap X := by
  intro r
  by_cases hg : Good X {r}
  · exact ⟨0, fun s hs _ => good_mono X (Finset.singleton_subset_iff.mpr hs) hg⟩
  · have e : Edge X {r} ∅ := ⟨r,by simp,by simp,hg⟩
    cases h with
    | intro _ _ q hq hh =>
      obtain ⟨m,hm⟩ := Ordinal.lt_omega0.mp (hq _ e)
      refine ⟨m+1,?_⟩
      intro s hs hn
      apply finite_rank_card_good X m {r} s (Finset.singleton_subset_iff.mpr hs)
      · simpa [Nat.add_comm] using hn
      · exact hm ▸ hh _ e

theorem radul_of_omega_cap (h : OmegaCap X) : RadulLE X ∅ Ordinal.omega0 := by
  let W : Finset ℕ → Ordinal.{0} → Prop := fun s p =>
    (s = ∅ ∧ p = Ordinal.omega0) ∨
      ∃ r ∈ s, ∃ N : ℕ, (∀ t : Finset ℕ, r ∈ t → N < t.card → Good X t) ∧
        s.card ≤ N ∧ p = ((N-s.card : ℕ) : Ordinal.{0})
  have hstep : ∀ s p, W s p → ∀ t, Edge X t s → ∃ q, q < p ∧ W t q := by
    intro s p hw t ht
    obtain ⟨k,hk,rfl,hbad⟩ := ht
    rcases hw with ⟨rfl,rfl⟩ | ⟨r,hr,N,hN,hcard,rfl⟩
    · obtain ⟨N,hN⟩ := h k
      have hmem : k ∈ insert k (∅ : Finset ℕ) := by simp
      have hle : (insert k (∅ : Finset ℕ)).card ≤ N :=
        le_of_not_gt (fun hgt => hbad (hN _ hmem hgt))
      exact ⟨((N-(insert k (∅ : Finset ℕ)).card : ℕ) : Ordinal.{0}),
        Ordinal.nat_lt_omega0 _, Or.inr ⟨k,hmem,N,hN,hle,rfl⟩⟩
    · have hr' : r ∈ insert k s := Finset.mem_insert_of_mem hr
      have hle : (insert k s).card ≤ N :=
        le_of_not_gt (fun hgt => hbad (hN _ hr' hgt))
      have hcd := Finset.card_insert_of_not_mem hk
      have hlt : N-(insert k s).card < N-s.card := by omega
      refine ⟨((N-(insert k s).card : ℕ) : Ordinal.{0}), ?_,
        Or.inr ⟨r,hr',N,hN,hle,rfl⟩⟩
      exact_mod_cast hlt
  obtain ⟨ha,hle⟩ := acc_rank_budget W hstep Ordinal.omega0 ∅ (Or.inl ⟨rfl,rfl⟩)
  exact radul_of_acc X ha _ hle

/-- A single distinguished color has a mesh cap independent of later scales.
This is stronger than merely having rank at most omega. -/
def UniformFirst (A : Set X) : Prop :=
  ∀ k : ℕ, ∃ (D : ℝ) (N : ℕ), 0 ≤ D ∧
    ∀ a : Finset ℕ, k ∉ a → N ≤ a.card →
      ∃ F : ℕ → Set (Set X),
        (∀ r ∈ insert k a, BoundedFamily (F r)) ∧
        (∀ r ∈ insert k a, SeparatedFamily (r : ℝ) (F r)) ∧
        (∀ x ∈ A, ∃ r ∈ insert k a, ∃ U ∈ F r, x ∈ U) ∧
        (∀ U ∈ F k, ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ D)

theorem fixed_mesh_shared (A B : Set X) (hAB : A ∪ B = Set.univ)
    (a : Finset ℕ) (k c : ℕ) (D : ℝ) (hD0 : 0 ≤ D)
    (hthreshold : 2*(k : ℝ)+D ≤ (c : ℝ))
    (F : ℕ → Set (Set X))
    (hFb : ∀ r ∈ insert k a, BoundedFamily (F r))
    (hFs : ∀ r ∈ insert k a, SeparatedFamily (r : ℝ) (F r))
    (hFc : ∀ x ∈ A, ∃ r ∈ insert k a, ∃ U ∈ F r, x ∈ U)
    (hD : ∀ U ∈ F k, ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ D) :
    SharedCertificate A B a k c := by
  classical
  intro b g hk hd hdom hc hb
  obtain ⟨G, hGb, hGs, hGc⟩ := goodOn_of_good B (b.image g) hb
  have hgk : g k ∈ b.image g := Finset.mem_image.mpr ⟨k, hk, rfl⟩
  have hsep : SeparatedFamily (2*(k : ℝ)+D) (G (g k)) := by
    have hle : (c : ℝ) ≤ (g k : ℝ) := by exact_mod_cast hc
    intro U hU V hV hne x hx y hy
    exact hthreshold.trans (hle.trans (hGs (g k) hgk U hU V hV hne x hx y hy))
  obtain ⟨H, hHb, hHs, hHc⟩ := saturate_family (F k) (G (g k)) (k : ℝ) D
    (by positivity) hD0 hD
    (hFs k (Finset.mem_insert_self _ _)) hsep (hGb (g k) hgk)
  let J : ℕ → Set (Set X) := fun r => if r = k then H else if r ∈ a then F r else G (g r)
  refine ⟨J, ?_, ?_, ?_⟩
  · intro r hr
    by_cases hrk : r = k
    · subst r
      simpa only [J, if_pos rfl] using hHb
    · by_cases hra : r ∈ a
      · simpa only [J, if_neg hrk, if_pos hra] using hFb r (Finset.mem_insert_of_mem hra)
      · have hrb := (Finset.mem_union.mp hr).resolve_left hra
        simpa only [J, if_neg hrk, if_neg hra] using hGb (g r) (Finset.mem_image.mpr ⟨r, hrb, rfl⟩)
  · intro r hr
    by_cases hrk : r = k
    · subst r
      simpa only [J, if_pos rfl] using hHs
    · by_cases hra : r ∈ a
      · simpa only [J, if_neg hrk, if_pos hra] using hFs r (Finset.mem_insert_of_mem hra)
      · have hrb := (Finset.mem_union.mp hr).resolve_left hra
        have hle : (r : ℝ) ≤ (g r : ℝ) := by exact_mod_cast hdom r hrb
        simp only [J, if_neg hrk, if_neg hra]
        intro U hU V hV hne x hx y hy
        exact hle.trans (hGs (g r) (Finset.mem_image.mpr ⟨r, hrb, rfl⟩)
          U hU V hV hne x hx y hy)
  · intro x
    have hx : x ∈ A ∪ B := by rw [hAB]; exact Set.mem_univ x
    rcases hx with hx | hx
    · obtain ⟨r, hr, U, hU, hxU⟩ := hFc x hx
      rcases Finset.mem_insert.mp hr with hrk | hra
      · subst r
        obtain ⟨V, hV, hxV⟩ := hHc x (Or.inl ⟨U, hU, hxU⟩)
        exact ⟨k, Finset.mem_union_right _ hk, V, by simpa only [J, if_pos rfl] using hV, hxV⟩
      · have hrk : r ≠ k := fun he => Finset.disjoint_left.mp hd hra (he.symm ▸ hk)
        exact ⟨r, Finset.mem_union_left _ hra, U, by simpa only [J, if_neg hrk, if_pos hra] using hU, hxU⟩
    · obtain ⟨q, hq, U, hU, hxU⟩ := hGc x hx
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hq
      by_cases hrk : r = k
      · subst r
        obtain ⟨V, hV, hxV⟩ := hHc x (Or.inr ⟨U, hU, hxU⟩)
        exact ⟨k, Finset.mem_union_right _ hk, V, by simpa only [J, if_pos rfl] using hV, hxV⟩
      · have hra : r ∉ a := fun ha => Finset.disjoint_left.mp hd ha hr
        exact ⟨r, Finset.mem_union_right _ hr, U, by simpa only [J, if_neg hrk, if_neg hra] using hU, hxU⟩



theorem omega_union_uniform_first (A B : Set X) (hAB : A ∪ B = Set.univ)
    (hA : UniformFirst A) (hB : RadulLE B ∅ Ordinal.omega0) :
    RadulLE X ∅ Ordinal.omega0 := by
  apply radul_of_omega_cap
  intro k
  obtain ⟨D,N,hD,hA'⟩ := hA k
  obtain ⟨c,hc⟩ := exists_nat_gt (2*(k : ℝ)+D)
  let g : ℕ → ℕ := fun r => r+c
  have hg : Function.Injective g := by
    intro x y he
    dsimp [g] at he
    omega
  obtain ⟨M,hM⟩ := omega_cap_of_radul hB (g k)
  refine ⟨N+M+1,?_⟩
  intro s hk hs
  have hcard : N ≤ (s.erase k).card := by
    have he := Finset.card_erase_add_one hk
    omega
  obtain ⟨a,ha,hac⟩ := Finset.exists_subset_card_eq hcard
  let b := s \ a
  have has : a ⊆ s := ha.trans (Finset.erase_subset _ _)
  have hka : k ∉ a := fun h => (Finset.not_mem_erase k s) (ha h)
  have hkb : k ∈ b := Finset.mem_sdiff.mpr ⟨hk,hka⟩
  have hdis : Disjoint a b := by
    apply Finset.disjoint_left.mpr
    intro x hx hxb
    exact (Finset.mem_sdiff.mp hxb).2 hx
  have hu : a ∪ b = s := by
    ext x
    simp only [b,Finset.mem_union,Finset.mem_sdiff]
    constructor
    · rintro (hx | ⟨hx,_⟩)
      · exact has hx
      · exact hx
    · intro hx
      by_cases hx' : x ∈ a
      · exact Or.inl hx'
      · exact Or.inr ⟨hx,hx'⟩
  have hbc : b.card = s.card-N := by
    dsimp [b]
    rw [Finset.card_sdiff has,hac]
  have hbig : M < (b.image g).card := by
    rw [Finset.card_image_of_injective b hg,hbc]
    omega
  have hgood : Good B (b.image g) := hM _ (Finset.mem_image.mpr ⟨k,hkb,rfl⟩) hbig
  obtain ⟨F,hFb,hFs,hFc,hmesh⟩ := hA' a hka hac.ge
  have hcert := fixed_mesh_shared A B hAB a k c D hD hc.le F hFb hFs hFc hmesh
  have hfinal := hcert b g hkb hdis (fun r _ => Nat.le_add_right r c)
    (Nat.le_add_left c k) hgood
  rwa [hu] at hfinal

end OmegaUnion
#print axioms finite_rank_card_good
#print axioms omega_cap_of_radul
#print axioms radul_of_omega_cap
#print axioms omega_union_uniform_first
end OrdinalUnion


namespace OrdinalUnion
open P1004
section FixedResidual
variable {X : Type u} [MetricSpace X]

/-- One bounded separated family at each scale leaves a finite-rank remainder.
This explicit form of the complementary-finite hypothesis supplies
a first-color diameter cap independent of all subsequent scales. -/
def FixedFiniteResidual (A : Set X) : Prop :=
  ∀ k : ℕ, ∃ (F : Set (Set X)) (R : Set X) (D : ℝ) (n : ℕ),
    0 ≤ D ∧
    (∀ U ∈ F, ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ D) ∧
    SeparatedFamily (k : ℝ) F ∧
    (∀ x ∈ A, (∃ U ∈ F, x ∈ U) ∨ x ∈ R) ∧
    RadulLE R ∅ (n : Ordinal.{0})

theorem uniformFirst_of_fixed_residual (A : Set X) (hA : FixedFiniteResidual A) :
    UniformFirst A := by
  classical
  intro k
  obtain ⟨F,R,D,n,hD,hmesh,hsep,hcov,hrank⟩ := hA k
  refine ⟨D,n+1,hD,?_⟩
  intro a hka hcard
  have hg : Good R a := by
    apply finite_rank_card_good R n ∅ a (Finset.empty_subset _)
    · simpa using (show n < a.card by omega)
    · exact hrank
  obtain ⟨G,hGb,hGs,hGc⟩ := goodOn_of_good R a hg
  let H : ℕ → Set (Set X) := fun r => if r=k then F else G r
  refine ⟨H,?_,?_,?_,?_⟩
  · intro r hr
    by_cases hrk : r=k
    · subst r
      simpa [H] using (show BoundedFamily F from ⟨D,hmesh⟩)
    · have hra := (Finset.mem_insert.mp hr).resolve_left hrk
      simpa only [H,if_neg hrk] using hGb r hra
  · intro r hr
    by_cases hrk : r=k
    · subst r
      simpa [H] using hsep
    · have hra := (Finset.mem_insert.mp hr).resolve_left hrk
      simpa only [H,if_neg hrk] using hGs r hra
  · intro x hx
    rcases hcov x hx with ⟨U,hU,hxU⟩ | hxR
    · exact ⟨k,Finset.mem_insert_self _ _,U,by simpa [H] using hU,hxU⟩
    · obtain ⟨r,hr,U,hU,hxU⟩ := hGc x hxR
      have hrk : r ≠ k := fun h => hka (h ▸ hr)
      exact ⟨r,Finset.mem_insert_of_mem hr,U,by simpa [H,hrk] using hU,hxU⟩
  · simpa [H] using hmesh

theorem omega_union_fixed_residual (A B : Set X) (hAB : A ∪ B = Set.univ)
    (hA : FixedFiniteResidual A) (hB : RadulLE B ∅ Ordinal.omega0) :
    RadulLE X ∅ Ordinal.omega0 :=
  omega_union_uniform_first A B hAB (uniformFirst_of_fixed_residual A hA) hB

end FixedResidual
#print axioms omega_union_fixed_residual
end OrdinalUnion
