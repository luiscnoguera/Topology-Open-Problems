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
    (compose : ∀ s e B, P e → (∀ k ∈ e, Q (B k)) →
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
    (compose : ∀ s e B, P e → (∀ k ∈ e, Q (B k)) →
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
