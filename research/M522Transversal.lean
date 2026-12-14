import Mathlib

open Set

namespace M522

variable {X : Type*} [TopologicalSpace X]

/-- A dense set meeting the complement of every disjoint pair of nonempty
open sets is connected, provided it is nonempty. -/
theorem connected_of_separator_hits (W : Set X) (hd : Dense W)
    (hne : W.Nonempty)
    (hh : ∀ U V : Set X, IsOpen U → IsOpen V → U.Nonempty → V.Nonempty →
      Disjoint U V → ((U ∪ V)ᶜ ∩ W).Nonempty) :
    IsConnected W := by
  refine ⟨hne, ?_⟩
  intro U V hu hv hcov hU hV
  by_contra h
  have hdUV : Disjoint U V := by
    rw [Set.disjoint_iff_inter_eq_empty]
    by_contra hn
    have hneUV : (U ∩ V).Nonempty := Set.nonempty_iff_ne_empty.mpr hn
    obtain ⟨x, hx, hxW⟩ := (dense_iff_inter_open.mp hd) (U ∩ V) (hu.inter hv) hneUV
    exact h ⟨x, hxW, hx⟩
  obtain ⟨x, hx, hxW⟩ := hh U V hu hv
    (hU.mono Set.inter_subset_right) (hV.mono Set.inter_subset_right) hdUV
  exact hx (hcov hxW)

/-- The transversal construction used in Lipham's answer. The demands
include all nonempty open sets and all closed separators. The existence
of sufficiently many dense composants is the external Smith input. -/
theorem choose_transversal {J I : Type*} [Nonempty J]
    (C : J → Set X) (D : I → Set X) (e : I ↪ J)
    (hC : ∀ j, (C j).Nonempty)
    (hpair : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    (hmeet : ∀ i j, (D i ∩ C j).Nonempty)
    (hopen : ∀ U : Set X, IsOpen U → U.Nonempty → ∃ i, D i = U)
    (hsep : ∀ U V : Set X, IsOpen U → IsOpen V → U.Nonempty →
      V.Nonempty → Disjoint U V → ∃ i, D i = (U ∪ V)ᶜ)
    (hproper : ∀ S : Set X, IsClosed S → IsPreconnected S → S ≠ univ →
      S.Nonempty → ∃ j, S ⊆ C j) :
    ∃ f : J → X, Function.Injective f ∧ Dense (range f) ∧ IsConnected (range f) ∧
      ∀ S : Set X, S ⊆ range f → IsPreconnected S → ¬ Dense S → S.Subsingleton := by
  classical
  have hex : ∀ j, ∃ x ∈ C j, ∀ i, e i = j → x ∈ D i := by
    intro j
    by_cases hj : ∃ i, e i = j
    · obtain ⟨i, hi⟩ := hj
      obtain ⟨x, hxD, hxC⟩ := hmeet i j
      refine ⟨x, hxC, ?_⟩
      intro k hk
      have hki : k = i := e.injective (hk.trans hi.symm)
      simpa only [hki] using hxD
    · obtain ⟨x, hx⟩ := hC j
      exact ⟨x, hx, fun i hi => (hj ⟨i, hi⟩).elim⟩
  choose f hf hD using hex
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    exact Set.disjoint_left.mp (hpair i j hne) (hf i) (hij ▸ hf j)
  have hhit : ∀ i, (D i ∩ range f).Nonempty :=
    fun i => ⟨f (e i), hD (e i) i rfl, ⟨e i, rfl⟩⟩
  have hd : Dense (range f) := by
    rw [dense_iff_inter_open]
    intro U hu hU
    obtain ⟨i, hi⟩ := hopen U hu hU
    simpa only [hi] using hhit i
  have hn : (range f).Nonempty := ⟨f (Classical.choice ‹Nonempty J›), ⟨_, rfl⟩⟩
  have hc : IsConnected (range f) := connected_of_separator_hits _ hd hn (by
    intro U V hu hv hU hV huv
    obtain ⟨i, hi⟩ := hsep U V hu hv hU hV huv
    simpa only [hi] using hhit i)
  refine ⟨f, hinj, hd, hc, ?_⟩
  intro S hs hp hnd x hx y hy
  have hcl : closure S ≠ univ := fun h => hnd (dense_iff_closure_eq.mpr h)
  obtain ⟨j, hj⟩ := hproper (closure S) isClosed_closure hp.closure hcl
    ⟨x, subset_closure hx⟩
  obtain ⟨i, hi⟩ := hs hx
  obtain ⟨k, hk⟩ := hs hy
  have hidx : ∀ l, f l ∈ C j → l = j := by
    intro l hl
    by_contra hne
    exact Set.disjoint_left.mp (hpair l j hne) (hf l) hl
  have h1 : i = j := hidx i (hi.symm ▸ hj (subset_closure hx))
  have h2 : k = j := hidx k (hk.symm ▸ hj (subset_closure hy))
  calc
    x = f i := hi.symm
    _ = f k := congrArg f (h1.trans h2.symm)
    _ = y := hk

end M522
#print axioms M522.connected_of_separator_hits
#print axioms M522.choose_transversal
