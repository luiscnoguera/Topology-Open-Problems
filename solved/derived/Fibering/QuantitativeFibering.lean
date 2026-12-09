import P1004

/-! Geometric witness for a quantitative fibering theorem.
Uniformity across all coarse fibers at the same scale is explicit. -/
namespace QuantitativeFibering
open P1004
set_option autoImplicit false
set_option warningAsError true
universe u

section Witness
variable {X Y : Type u} [MetricSpace X] [MetricSpace Y]

/-- Combine uniform covers inside coarse fibers of separated base sets.
No rank assumption is needed for this geometric part. -/
theorem fiber_cover {I : Type u} {J : I → Type u}
    (f : X → Y) (e : I → ℝ) (r : ∀ i, J i → ℝ)
    (F : I → Set (Set Y)) (G : ∀ i, Set Y → J i → Set (Set X))
    (hcontrol : ∀ i j x y, dist x y < r i j → dist (f x) (f y) < e i)
    (hFs : ∀ i, SeparatedFamily (e i) (F i))
    (hGc : ∀ i U, U ∈ F i → ∀ x, f x ∈ U →
      ∃ j V, V ∈ G i U j ∧ x ∈ V)
    (hFc : ∀ y, ∃ i U, U ∈ F i ∧ y ∈ U)
    (hGb : ∀ i j, ∃ D : ℝ, ∀ U ∈ F i, ∀ V ∈ G i U j,
      ∀ x ∈ V, ∀ y ∈ V, dist x y ≤ D)
    (hGs : ∀ i U, U ∈ F i → ∀ j, SeparatedFamily (r i j) (G i U j))
    (hsub : ∀ i U, U ∈ F i → ∀ j V, V ∈ G i U j → V ⊆ f ⁻¹' U) :
    ∃ P : ∀ i, J i → Set (Set X),
      (∀ i j, BoundedFamily (P i j)) ∧
      (∀ i j, SeparatedFamily (r i j) (P i j)) ∧
      (∀ x : X, ∃ i j V, V ∈ P i j ∧ x ∈ V) := by
  classical
  let P : ∀ i, J i → Set (Set X) := fun i j => {V | ∃ U ∈ F i, V ∈ G i U j}
  refine ⟨P, ?_, ?_, ?_⟩
  · intro i j
    obtain ⟨D, hD⟩ := hGb i j
    refine ⟨D, ?_⟩
    intro V hV x hx y hy
    obtain ⟨U, hU, hVU⟩ := hV
    exact hD U hU V hVU x hx y hy
  · intro i j V hV W hW hne x hx y hy
    obtain ⟨U, hU, hVU⟩ := hV
    obtain ⟨T, hT, hWT⟩ := hW
    by_cases h : U = T
    · subst T
      exact hGs i U hU j V hVU W hWT hne x hx y hy
    · have hxU : f x ∈ U := hsub i U hU j V hVU hx
      have hyT : f y ∈ T := hsub i T hT j W hWT hy
      have hsep := hFs i U hU T hT h (f x) hxU (f y) hyT
      exact le_of_not_gt (fun hlt => (not_lt_of_ge hsep) (hcontrol i j x y hlt))
  · intro x
    obtain ⟨i, U, hU, hxU⟩ := hFc (f x)
    obtain ⟨j, V, hV, hxV⟩ := hGc i U hU x hxU
    exact ⟨i, j, V, ⟨U, hU, hV⟩, hxV⟩

/-- Uniform diameter bound on fibers of all base sets of diameter at most D. -/
def FiberGood (f : X → Y) (s : Finset ℕ) : Prop :=
  ∀ D : ℝ, 0 ≤ D → ∃ C : ℝ, 0 ≤ C ∧
    ∀ U : Set Y, (∀ y ∈ U, ∀ z ∈ U, dist y z ≤ D) →
      ∃ F : ℕ → Set (Set X),
        (∀ r ∈ s, ∀ V ∈ F r, V ⊆ f ⁻¹' U) ∧
        (∀ r ∈ s, ∀ V ∈ F r, ∀ x ∈ V, ∀ y ∈ V, dist x y ≤ C) ∧
        (∀ r ∈ s, SeparatedFamily (r : ℝ) (F r)) ∧
        (∀ x, f x ∈ U → ∃ r ∈ s, ∃ V ∈ F r, x ∈ V)

/-- Fiber feasibility is hereditary upward in the requested scale sets. -/
theorem fiberGood_mono (f : X → Y) {s t : Finset ℕ} (hst : s ⊆ t)
    (hs : FiberGood f s) : FiberGood f t := by
  classical
  intro D hD
  obtain ⟨C, hC, h⟩ := hs D hD
  refine ⟨C, hC, ?_⟩
  intro U hU
  obtain ⟨F, hsub, hb, hsep, hc⟩ := h U hU
  refine ⟨fun r => if r ∈ s then F r else ∅, ?_, ?_, ?_, ?_⟩
  · intro r hr V hV
    by_cases hm : r ∈ s
    · exact hsub r hm V (by simpa only [if_pos hm] using hV)
    · simp [hm] at hV
  · intro r hr V hV
    by_cases hm : r ∈ s
    · exact hb r hm V (by simpa only [if_pos hm] using hV)
    · simp [hm] at hV
  · intro r hr
    by_cases hm : r ∈ s
    · simpa only [if_pos hm] using hsep r hm
    · simp only [if_neg hm]
      exact fun V hV => (Set.not_mem_empty V hV).elim
  · intro x hx
    obtain ⟨r, hr, V, hV, hxV⟩ := hc x hx
    exact ⟨r, hst hr, V, by simpa only [if_pos hr] using hV, hxV⟩

end Witness
#print axioms fiber_cover
#print axioms fiberGood_mono
end QuantitativeFibering


namespace QuantitativeFibering
open P1004
section Abstract
/-- The metric obstruction construction only uses a predicate on finite scales. -/
def PEdge (P : Finset ℕ → Prop) (t s : Finset ℕ) : Prop :=
  ∃ r : ℕ, r ∉ s ∧ t = insert r s ∧ ¬ P t

def PMaxEdge (P : Finset ℕ → Prop) (t s : Finset ℕ) : Prop :=
  ∃ r : ℕ, (∀ q ∈ s, q < r) ∧ t = insert r s ∧ ¬ P t

theorem predicate_wf (P : Finset ℕ → Prop)
    (hmono : ∀ {s t}, s ⊆ t → P s → P t)
    (h : Acc (PEdge P) (∅ : Finset ℕ)) : WellFounded (PEdge P) := by
  constructor
  intro s
  induction s using Finset.induction_on with
  | empty => exact h
  | @insert r s hr ih =>
    by_cases hg : P (insert r s)
    · constructor
      intro t ht
      obtain ⟨q, _, rfl, hb⟩ := ht
      exact (hb (hmono (Finset.subset_insert _ _) hg)).elim
    · exact ih.inv ⟨r, hr, rfl, hg⟩

structure PredicateState (Q : Finset ℕ → Prop) (s : Finset ℕ) where
  e : Finset ℕ
  u : Finset ℕ
  B : ℕ → Finset ℕ
  eSub : e ⊆ s
  uSub : u ⊆ s
  good : ∀ k ∈ e, Q (B k)
  sub : ∀ k ∈ e, B k ⊆ s
  maxima : ∀ k ∈ e, ∀ r ∈ B k, r ≤ k
  sep : ∀ k ∈ e, ∀ l ∈ e, k ≠ l → Disjoint (B k) (B l)
  unfinished : ∀ k ∈ e, Disjoint u (B k)

def emptyPredicateState (Q : Finset ℕ → Prop) : PredicateState Q (∅ : Finset ℕ) where
  e := ∅
  u := ∅
  B := fun _ => ∅
  eSub := by simp
  uSub := by simp
  good := by simp
  sub := by simp
  maxima := by simp
  sep := by simp
  unfinished := by simp

/-- Every new-maximum obstruction step either extends the unfinished
block or completes a feasible block and strictly advances the outer tree. -/
theorem predicate_step (P Q T : Finset ℕ → Prop)
    (compose : ∀ (s e : Finset ℕ) (B : ℕ → Finset ℕ), P e → (∀ k ∈ e, Q (B k)) →
      (∀ k ∈ e, B k ⊆ s) → (∀ k ∈ e, ∀ r ∈ B k, r ≤ k) →
      (∀ k ∈ e, ∀ l ∈ e, k ≠ l → Disjoint (B k) (B l)) → T s)
    (hX : WellFounded (PEdge P)) (hY : WellFounded (PEdge Q))
    {s t : Finset ℕ} (st : PredicateState Q s) (ht : PMaxEdge T t s) :
    ∃ st' : PredicateState Q t,
      Step (rank hY ∅) (rank hX st'.e, rank hY st'.u)
        (rank hX st.e, rank hY st.u) := by
  classical
  obtain ⟨r, hr, rfl, hb⟩ := ht
  have hrs : r ∉ s := fun h => (lt_irrefl r) (hr r h)
  have hre : r ∉ st.e := fun h => hrs (st.eSub h)
  have hru : r ∉ st.u := fun h => hrs (st.uSub h)
  have hsub {a : Finset ℕ} (ha : a ⊆ s) : a ⊆ insert r s :=
    fun _ hx => Finset.mem_insert_of_mem (ha hx)
  have hins {a : Finset ℕ} (ha : a ⊆ s) : insert r a ⊆ insert r s := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (ha hx)
  have hnewdis (k : ℕ) (hk : k ∈ st.e) :
      Disjoint (insert r st.u) (st.B k) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hrs (st.sub k hk hy)
    · exact Finset.disjoint_left.mp (st.unfinished k hk) hx hy
  by_cases hg : Q (insert r st.u)
  · let B' : ℕ → Finset ℕ := fun k => if k = r then insert r st.u else st.B k
    have hgood : ∀ k ∈ insert r st.e, Q (B' k) := by
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · simpa [B'] using hg
      · have hne : k ≠ r := fun h => hre (h ▸ hk)
        simpa [B', hne] using st.good k hk
    have hbs : ∀ k ∈ insert r st.e, B' k ⊆ insert r s := by
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · simpa [B'] using hins st.uSub
      · have hne : k ≠ r := fun h => hre (h ▸ hk)
        simpa [B', hne] using hsub (st.sub k hk)
    have hmax : ∀ k ∈ insert r st.e, ∀ q ∈ B' k, q ≤ k := by
      intro k hk q hq
      rcases Finset.mem_insert.mp hk with hkr | hk
      · subst k
        have hqu : q ∈ insert r st.u := by simpa [B'] using hq
        rcases Finset.mem_insert.mp hqu with rfl | hqu
        · exact le_rfl
        · exact (hr q (st.uSub hqu)).le
      · have hne : k ≠ r := fun h => hre (h ▸ hk)
        exact st.maxima k hk q (by simpa [B', hne] using hq)
    have hsep : ∀ k ∈ insert r st.e, ∀ l ∈ insert r st.e,
        k ≠ l → Disjoint (B' k) (B' l) := by
      intro k hk l hl hne
      rcases Finset.mem_insert.mp hk with heq | hk
      · subst k
        rcases Finset.mem_insert.mp hl with heq | hl
        · subst l
          exact (hne rfl).elim
        · simpa [B', Ne.symm hne] using hnewdis l hl
      · have hkr : k ≠ r := fun h => hre (h ▸ hk)
        rcases Finset.mem_insert.mp hl with heq | hl
        · subst l
          simpa [B', hkr] using (hnewdis k hk).symm
        · have hlr : l ≠ r := fun h => hre (h ▸ hl)
          simpa [B', hkr, hlr] using st.sep k hk l hl hne
    let st' : PredicateState Q (insert r s) :=
      ⟨insert r st.e, ∅, B', hins st.eSub, by simp, hgood, hbs,
        hmax, hsep, by simp⟩
    have hbad : ¬ P (insert r st.e) := by
      intro he
      exact hb (compose (insert r s) (insert r st.e) B'
        he hgood hbs hmax hsep)
    refine ⟨st', Or.inr ⟨?_, rfl⟩⟩
    exact rank_strict hX ⟨r, hre, rfl, hbad⟩
  · let st' : PredicateState Q (insert r s) :=
      ⟨st.e, insert r st.u, st.B, hsub st.eSub, hins st.uSub,
        st.good, fun k hk => hsub (st.sub k hk), st.maxima, st.sep, hnewdis⟩
    refine ⟨st', Or.inl ⟨rfl, ?_⟩⟩
    exact rank_strict hY ⟨r, hru, rfl, hg⟩


/-- Generic ordinal composition theorem: geometry is needed only in compose. -/
theorem predicate_product_budget (P Q T : Finset ℕ → Prop)
    (compose : ∀ (s e : Finset ℕ) (B : ℕ → Finset ℕ), P e → (∀ k ∈ e, Q (B k)) →
      (∀ k ∈ e, B k ⊆ s) → (∀ k ∈ e, ∀ r ∈ B k, r ≤ k) →
      (∀ k ∈ e, ∀ l ∈ e, k ≠ l → Disjoint (B k) (B l)) → T s)
    (mp : ∀ {s t}, s ⊆ t → P s → P t)
    (mq : ∀ {s t}, s ⊆ t → Q s → Q t)
    (hp : Acc (PEdge P) (∅ : Finset ℕ))
    (hq : Acc (PEdge Q) (∅ : Finset ℕ)) :
    ∃ h : Acc (PMaxEdge T) (∅ : Finset ℕ),
      h.rank ≤ (hq.rank + 1) * hp.rank + hq.rank := by
  let wp := predicate_wf P mp hp
  let wq := predicate_wf Q mq hq
  let W : Finset ℕ → Ordinal.{0} → Prop := fun s p =>
    ∃ st : PredicateState Q s, p = potential (rank wq ∅) (rank wp st.e) (rank wq st.u)
  have hs : ∀ s p, W s p → ∀ t, PMaxEdge T t s → ∃ q, q < p ∧ W t q := by
    intro s p h t ht
    obtain ⟨st, rfl⟩ := h
    obtain ⟨st', hstep⟩ := predicate_step P Q T compose wp wq st ht
    exact ⟨potential (rank wq ∅) (rank wp st'.e) (rank wq st'.u),
      ordinal_descent (rank wq ∅) hstep, ⟨st', rfl⟩⟩
  exact acc_rank_budget W hs _ ∅ ⟨emptyPredicateState Q, rfl⟩

end Abstract
#print axioms predicate_product_budget
end QuantitativeFibering


namespace QuantitativeFibering
open P1004

section Quantitative
variable {X Y : Type u} [MetricSpace X] [MetricSpace Y]

/-- Reindex base scales using a strictly increasing control function. -/
def BaseGood (Y : Type u) [MetricSpace Y] (c : ℕ → ℕ) (s : Finset ℕ) : Prop :=
  Good Y (s.image c)

theorem baseGood_mono (c : ℕ → ℕ) {s t : Finset ℕ} (h : s ⊆ t)
    (hg : BaseGood Y c s) : BaseGood Y c t :=
  good_mono Y (Finset.image_subset_image h) hg

theorem base_rank_le (c : ℕ → ℕ) (hc : StrictMono c)
    (h : Acc (Edge Y) (∅ : Finset ℕ)) :
    ∃ hb : Acc (PEdge (BaseGood Y c)) (∅ : Finset ℕ), hb.rank ≤ h.rank := by
  apply acc_rank_simulation (R := PEdge (BaseGood Y c)) (S := Edge Y)
    (fun s t => s.image c = t) _ ∅ h ∅ (by simp)
  intro s t he s' hs
  subst t
  obtain ⟨r, hr, rfl, hb⟩ := hs
  refine ⟨insert (c r) (s.image c), ⟨c r, ?_, rfl, ?_⟩, Finset.image_insert _ _ _⟩
  · intro hm
    obtain ⟨q, hq, hqr⟩ := Finset.mem_image.mp hm
    exact hr (hc.injective hqr ▸ hq)
  · intro hg
    apply hb
    unfold BaseGood
    rwa [Finset.image_insert]

/-- Uniform covers of bounded preimages give the block composition witness
for the same scheduler as P1004. -/
theorem finite_fiber_product (f : X → Y) (c : ℕ → ℕ)
    (hcontrol : ∀ r k : ℕ, r ≤ k → ∀ x y : X,
      dist x y < (r : ℝ) → dist (f x) (f y) < (c k : ℝ))
    (s e : Finset ℕ) (B : ℕ → Finset ℕ)
    (he : BaseGood Y c e) (hg : ∀ k ∈ e, FiberGood f (B k))
    (hsub : ∀ k ∈ e, B k ⊆ s)
    (hmax : ∀ k ∈ e, ∀ r ∈ B k, r ≤ k)
    (hdis : ∀ k ∈ e, ∀ l ∈ e, k ≠ l → Disjoint (B k) (B l)) :
    Good X s := by
  classical
  obtain ⟨F, D, hD, hFb, hFs, hFc⟩ := (good_iff_common_bound Y (e.image c)).mp he
  have hbase (k : ℕ) (hk : k ∈ e) : c k ∈ e.image c :=
    Finset.mem_image.mpr ⟨k, hk, rfl⟩
  have hG : ∀ k : ℕ, ∃ C : ℝ, ∃ G : Set Y → ℕ → Set (Set X),
      k ∈ e → ∀ U ∈ F (c k),
        (∀ r ∈ B k, ∀ V ∈ G U r, V ⊆ f ⁻¹' U) ∧
        (∀ r ∈ B k, ∀ V ∈ G U r, ∀ x ∈ V, ∀ y ∈ V, dist x y ≤ C) ∧
        (∀ r ∈ B k, SeparatedFamily (r : ℝ) (G U r)) ∧
        (∀ x, f x ∈ U → ∃ r ∈ B k, ∃ V ∈ G U r, x ∈ V) := by
    intro k
    by_cases hk : k ∈ e
    · obtain ⟨C, _, hC⟩ := hg k hk D hD
      have hex : ∀ U : Set Y, ∃ G : ℕ → Set (Set X), U ∈ F (c k) →
          (∀ r ∈ B k, ∀ V ∈ G r, V ⊆ f ⁻¹' U) ∧
          (∀ r ∈ B k, ∀ V ∈ G r, ∀ x ∈ V, ∀ y ∈ V, dist x y ≤ C) ∧
          (∀ r ∈ B k, SeparatedFamily (r : ℝ) (G r)) ∧
          (∀ x, f x ∈ U → ∃ r ∈ B k, ∃ V ∈ G r, x ∈ V) := by
        intro U
        by_cases hU : U ∈ F (c k)
        · obtain ⟨G, hG⟩ := hC U (hFb (c k) (hbase k hk) U hU)
          exact ⟨G, fun _ => hG⟩
        · exact ⟨fun _ => ∅, fun h => (hU h).elim⟩
      choose G hG using hex
      exact ⟨C, G, fun _ => hG⟩
    · exact ⟨0, fun _ _ => ∅, fun h => (hk h).elim⟩
  choose C G hG using hG
  let H (k r : ℕ) : Set (Set X) := {V | ∃ U ∈ F (c k), V ∈ G k U r}
  let P : ℕ → Set (Set X) := fun r =>
    if h : ∃ k ∈ e, r ∈ B k then H (Classical.choose h) r else ∅
  have hP (k : ℕ) (hk : k ∈ e) (r : ℕ) (hr : r ∈ B k) :
      P r = H k r := by
    have hex : ∃ l ∈ e, r ∈ B l := ⟨k, hk, hr⟩
    have hchoose := Classical.choose_spec hex
    have heq : Classical.choose hex = k := by
      by_contra hn
      exact (Finset.disjoint_left.mp (hdis _ hchoose.1 k hk hn)) hchoose.2 hr
    dsimp [P]
    rw [dif_pos hex, heq]
  refine ⟨P, ?_, ?_, ?_⟩
  · intro r hr
    by_cases h : ∃ k ∈ e, r ∈ B k
    · obtain ⟨k, hk, hrk⟩ := h
      rw [hP k hk r hrk]
      refine ⟨C k, ?_⟩
      intro V hV x hx y hy
      obtain ⟨U, hU, hv⟩ := hV
      exact (hG k hk U hU).2.1 r hrk V hv x hx y hy
    · have hp : P r = ∅ := dif_neg h
      rw [hp]
      exact ⟨0, fun V hV => (Set.not_mem_empty V hV).elim⟩
  · intro r hr
    by_cases h : ∃ k ∈ e, r ∈ B k
    · obtain ⟨k, hk, hrk⟩ := h
      rw [hP k hk r hrk]
      intro V hV W hW hne x hx y hy
      obtain ⟨U, hU, hv⟩ := hV
      obtain ⟨T, hT, hw⟩ := hW
      by_cases hut : U = T
      · subst T
        exact (hG k hk U hU).2.2.1 r hrk V hv W hw hne x hx y hy
      · have hxU : f x ∈ U := (hG k hk U hU).1 r hrk V hv hx
        have hyT : f y ∈ T := (hG k hk T hT).1 r hrk W hw hy
        have hsep := hFs (c k) (hbase k hk) U hU T hT hut (f x) hxU (f y) hyT
        exact le_of_not_gt (fun hlt => (not_lt_of_ge hsep)
          (hcontrol r k (hmax k hk r hrk) x y hlt))
    · have hp : P r = ∅ := dif_neg h
      rw [hp]
      exact fun V hV => (Set.not_mem_empty V hV).elim
  · intro x
    obtain ⟨q, hq, U, hU, hxU⟩ := hFc (f x)
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨r, hr, V, hV, hxV⟩ := (hG k hk U hU).2.2.2 x hxU
    refine ⟨r, hsub k hk hr, V, ?_, hxV⟩
    rw [hP k hk r hr]
    exact ⟨U, hU, hV⟩

/-- Quantitative fibering under one uniform obstruction rank for all bounded
base diameters, rather than a bound on individual fibers alone. -/
theorem fibering_radul_bound (f : X → Y) (c : ℕ → ℕ) (hc : StrictMono c)
    (hcontrol : ∀ r k : ℕ, r ≤ k → ∀ x y : X,
      dist x y < (r : ℝ) → dist (f x) (f y) < (c k : ℝ))
    (alpha beta : Ordinal.{0})
    (hbase : RadulLE Y ∅ alpha)
    (hfiber : ∃ h : Acc (PEdge (FiberGood f)) (∅ : Finset ℕ), h.rank ≤ beta) :
    RadulLE X ∅ ((beta + 1) * alpha + beta) := by
  obtain ⟨hy, hyl⟩ := acc_of_radul Y hbase
  obtain ⟨hb, hbl⟩ := base_rank_le c hc hy
  obtain ⟨hf, hfl⟩ := hfiber
  obtain ⟨hm, hml⟩ := predicate_product_budget (BaseGood Y c) (FiberGood f) (Good X)
    (finite_fiber_product f c hcontrol) (baseGood_mono c) (fiberGood_mono f) hb hf
  obtain ⟨hx, hxl⟩ := full_rank_le_max_rank X hm
  apply radul_of_acc X hx
  apply hxl.trans (hml.trans _)
  have hba := hbl.trans hyl
  have hmul : (hf.rank + 1) * hb.rank ≤ (beta + 1) * alpha :=
    (mul_le_mul_right' (add_le_add_right hfl 1) hb.rank).trans
      (mul_le_mul_left' hba (beta + 1))
  exact (add_le_add_right hmul hf.rank).trans
    (add_le_add_left hfl ((beta + 1) * alpha))

end Quantitative
#print axioms base_rank_le
#print axioms finite_fiber_product
#print axioms fibering_radul_bound
end QuantitativeFibering


namespace QuantitativeFibering
open P1004
section Projection
variable {X Y : Type u} [MetricSpace X] [MetricSpace Y]

/-- A product projection has uniform fiber covers whenever the other
factor is feasible at the same scales. -/
theorem projection_fiber_good (s : Finset ℕ) (h : Good Y s) :
    FiberGood (Prod.fst : X × Y → X) s := by
  obtain ⟨F, C, hC, hb, hs, hcov⟩ := (good_iff_common_bound Y s).mp h
  intro D hD
  refine ⟨max D C, hD.trans (le_max_left _ _), ?_⟩
  intro U hU
  let G : ℕ → Set (Set (X × Y)) := fun r => rectangles ({U} : Set (Set X)) (F r)
  refine ⟨G, ?_, ?_, ?_, ?_⟩
  · intro r hr V hV z hz
    obtain ⟨A, hA, B, hB, rfl⟩ := hV
    have he : A = U := hA
    exact he ▸ hz.1
  · intro r hr V hV x hx y hy
    obtain ⟨A, hA, B, hB, rfl⟩ := hV
    have he : A = U := hA
    subst A
    rw [Prod.dist_eq]
    exact max_le_max (hU x.1 hx.1 y.1 hy.1) (hb r hr B hB x.2 hx.2 y.2 hy.2)
  · intro r hr
    apply rectangles_separated (e := (r : ℝ)) le_rfl _ (hs r hr)
    intro A hA B hB hne
    exact (hne (hA.trans hB.symm)).elim
  · intro z hz
    obtain ⟨r, hr, V, hV, hzV⟩ := hcov z.2
    exact ⟨r, hr, U ×ˢ V, ⟨U, rfl, V, hV, rfl⟩, ⟨hz, hzV⟩⟩

/-- Conversely a single nonempty base point detects the other factor's
feasibility. Thus the new uniform fiber predicate is exact for projections. -/
theorem good_of_projection_fiber [Nonempty X] (s : Finset ℕ)
    (h : FiberGood (Prod.fst : X × Y → X) s) : Good Y s := by
  classical
  let x₀ : X := Classical.choice inferInstance
  obtain ⟨C, _, hC⟩ := h 0 le_rfl
  have hU : ∀ y ∈ ({x₀} : Set X), ∀ z ∈ ({x₀} : Set X), dist y z ≤ (0 : ℝ) := by
    intro y hy z hz
    have hy' : y = x₀ := hy
    have hz' : z = x₀ := hz
    subst y
    subst z
    simp
  obtain ⟨F, _, hb, hs, hcov⟩ := hC {x₀} hU
  let i : Y → X × Y := fun y => (x₀, y)
  let G : ℕ → Set (Set Y) := fun r => {V | ∃ U ∈ F r, V = i ⁻¹' U}
  have hdist (a b : Y) : dist (i a) (i b) = dist a b := by
    simp [i, Prod.dist_eq, max_eq_right dist_nonneg]
  refine ⟨G, ?_, ?_, ?_⟩
  · intro r hr
    refine ⟨C, ?_⟩
    intro V hV a ha b hb'
    obtain ⟨U, hU', rfl⟩ := hV
    rw [← hdist]
    exact hb r hr U hU' (i a) ha (i b) hb'
  · intro r hr V hV W hW hne a ha b hb'
    obtain ⟨U, hU', rfl⟩ := hV
    obtain ⟨T, hT, rfl⟩ := hW
    have hne' : U ≠ T := fun he => hne (congrArg (fun Z : Set (X × Y) => i ⁻¹' Z) he)
    rw [← hdist]
    exact hs r hr U hU' T hT hne' (i a) ha (i b) hb'
  · intro y
    obtain ⟨r, hr, U, hU', hy⟩ := hcov (i y) (by simp [i])
    exact ⟨r, hr, i ⁻¹' U, ⟨U, hU', rfl⟩, hy⟩

theorem projection_fiber_iff [Nonempty X] (s : Finset ℕ) :
    FiberGood (Prod.fst : X × Y → X) s ↔ Good Y s :=
  ⟨good_of_projection_fiber s, projection_fiber_good s⟩

end Projection
#print axioms projection_fiber_iff
end QuantitativeFibering
