import Mathlib

open Set

namespace M1523

variable {X I : Type*} [TopologicalSpace X]

/-- A connected set crossing an open set and its closed exterior hits its frontier. -/
theorem hits_frontier {C U : Set X} (hc : IsPreconnected C) (hu : IsOpen U)
    {x y : X} (hx : x ∈ C) (hy : y ∈ C) (hxU : x ∈ U)
    (hyU : y ∉ closure U) : (C ∩ frontier U).Nonempty := by
  classical
  by_contra h
  have hcov : C ⊆ U ∪ (closure U)ᶜ := by
    intro z hz
    by_cases hzU : z ∈ U
    · exact Or.inl hzU
    · right
      intro hzcl
      exact h ⟨z, hz, by
        rw [frontier, hu.interior_eq]
        exact ⟨hzcl, hzU⟩⟩
  obtain ⟨z, hzC, hzU, hzV⟩ := hc U (closure U)ᶜ hu isClosed_closure.isOpen_compl
    hcov ⟨x,hx,hxU⟩ ⟨y,hy,hyU⟩
  exact hzV (subset_closure hzU)

/-- Countable frontier witnesses charge each nondegenerate connected set
meeting the open ray to a point of a fixed countable subset. -/
theorem ray_hit (R D C : Set X) (hc : IsPreconnected C)
    (hsep : ∀ x ∉ R, ∀ y ≠ x, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      y ∉ closure U ∧ frontier U ⊆ D)
    (hn : ¬ C.Subsingleton) (hout : ¬ C ⊆ R) : (C ∩ D).Nonempty := by
  classical
  have hexR : ∃ x ∈ C, x ∉ R := by
    by_contra hh
    apply hout
    intro x hx
    by_contra hxR
    exact hh ⟨x,hx,hxR⟩
  obtain ⟨x,hx,hxR⟩ := hexR
  have hex : ∃ y ∈ C, y ≠ x := by
    by_contra h
    push_neg at h
    exact hn (fun a ha b hb => (h a ha).trans (h b hb).symm)
  obtain ⟨y,hy,hyx⟩ := hex
  obtain ⟨U,hu,hxU,hyU,hUD⟩ := hsep x hxR y hyx
  obtain ⟨z,hzC,hzF⟩ := hits_frontier hc hu hx hy hxU hyU
  exact ⟨z,hzC,hUD hzF⟩

/-- Disjoint nondegenerate connected sets off the remainder inject into
the countable frontier witness set. -/
theorem countable_off (R D : Set X) (C : I → Set X)
    (hd : D.Countable) (hc : ∀ i, IsPreconnected (C i))
    (hn : ∀ i, ¬ (C i).Subsingleton)
    (hdis : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    (hsep : ∀ x ∉ R, ∀ y ≠ x, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      y ∉ closure U ∧ frontier U ⊆ D) :
    {i | ¬ C i ⊆ R}.Countable := by
  classical
  let J := {i : I // ¬ C i ⊆ R}
  have he : ∀ j : J, ∃ z, z ∈ C j.val ∧ z ∈ D := fun j =>
    ray_hit R D (C j.val) (hc _) hsep (hn _) j.property
  choose w hw using he
  let f : J → D := fun j => ⟨w j,(hw j).2⟩
  letI : Countable D := hd.to_subtype
  have hi : Function.Injective f := by
    intro i j hij
    apply Subtype.ext
    by_contra hne
    have heq : w i = w j := congrArg Subtype.val hij
    exact Set.disjoint_left.mp (hdis i.val j.val hne) (hw i).1 (heq.symm ▸ (hw j).1)
  exact Set.countable_coe_iff.mp (Function.Injective.countable hi)

/-- The disjoint-family property is recovered by separating the two kinds
of indices: continua in the remainder, and those hitting the countable ray
witness. -/
theorem countable_family (R D : Set X) (C : I → Set X)
    (hd : D.Countable) (hc : ∀ i, IsPreconnected (C i))
    (hn : ∀ i, ¬ (C i).Subsingleton)
    (hdis : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    (hsep : ∀ x ∉ R, ∀ y ≠ x, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      y ∉ closure U ∧ frontier U ⊆ D)
    (hr : {i | C i ⊆ R}.Countable) : Countable I := by
  classical
  have ho := countable_off R D C hd hc hn hdis hsep
  have h : (Set.univ : Set I).Countable := by
    apply (hr.union ho).mono
    intro i _
    by_cases hi : C i ⊆ R
    · exact Or.inl hi
    · exact Or.inr hi
  exact Set.countable_univ_iff.mp h

end M1523

#print axioms M1523.hits_frontier
#print axioms M1523.ray_hit
#print axioms M1523.countable_off
#print axioms M1523.countable_family
