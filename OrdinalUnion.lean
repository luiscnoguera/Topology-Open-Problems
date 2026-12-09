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
