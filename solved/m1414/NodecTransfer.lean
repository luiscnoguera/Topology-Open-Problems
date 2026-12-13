import Mathlib

open Set Filter Topology

namespace M1414
set_option autoImplicit false
set_option warningAsError true

variable {X : Type*} [TopologicalSpace X] [T2Space X]

def Crowded (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ x : X, ¬ IsOpen ({x} : Set X)

def Nodec (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ A : Set X, interior (closure A) = ∅ → IsClosed A

/-- A discrete subset in a crowded Hausdorff space is nowhere dense,
so in a nodec space it is closed. -/
theorem discrete_closed (hc : Crowded X) (hn : Nodec X) (A : Set X)
    (hA : ∀ x ∈ A, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U ∩ A ⊆ {x}) :
    IsClosed A := by
  classical
  apply hn
  ext z
  simp only [mem_empty_iff_false, iff_false]
  intro hz
  obtain ⟨x,hxI,hxA⟩ := mem_closure_iff.mp (interior_subset hz)
    (interior (closure A)) isOpen_interior hz
  obtain ⟨U,hU,hxU,hUA⟩ := hA x hxA
  let W := U ∩ interior (closure A)
  have hw : IsOpen W := hU.inter isOpen_interior
  have hxW : x ∈ W := ⟨hxU,hxI⟩
  have hsub : W ⊆ {x} := by
    intro y hy
    by_cases he : y = x
    · exact mem_singleton_iff.mpr he
    · let V := W \ {x}
      have hV : IsOpen V := hw.sdiff isClosed_singleton
      have hyV : y ∈ V := ⟨hy,he⟩
      obtain ⟨b,hbV,hbA⟩ := mem_closure_iff.mp (interior_subset hy.2) V hV hyV
      exact False.elim (hbV.2 (hUA ⟨hbV.1.1,hbA⟩))
  have he : W = {x} := hsub.antisymm (singleton_subset_iff.mpr hxW)
  exact hc x (he ▸ hw)

/-- A sequence converging outside its range has discrete range.
This excludes all such sequences by the preceding closure lemma. -/
theorem seq_range_closed (hc : Crowded X) (hn : Nodec X)
    (u : ℕ → X) (a : X) (ht : Tendsto u atTop (𝓝 a))
    (hne : ∀ n, u n ≠ a) : IsClosed (range u) := by
  classical
  apply discrete_closed hc hn
  rintro x ⟨n,rfl⟩
  obtain ⟨P,Q,hP,hQ,hxP,haQ,hdis⟩ := t2_separation (hne n)
  have hev : ∀ᶠ k in atTop, u k ∈ Q := ht (hQ.mem_nhds haQ)
  obtain ⟨N,hN⟩ := eventually_atTop.mp hev
  let F := (u '' Iio N) \ {u n}
  have hF : F.Finite := ((finite_Iio N).image u).subset diff_subset
  refine ⟨P \ F,hP.sdiff hF.isClosed,⟨hxP,by simp [F]⟩,?_⟩
  rintro b ⟨hb,⟨k,rfl⟩⟩
  by_cases hk : k < N
  · by_cases he : u k = u n
    · exact mem_singleton_iff.mpr he
    · exact False.elim (hb.2 ⟨⟨k,hk,rfl⟩,he⟩)
  · exact False.elim (Set.disjoint_left.mp hdis hb.1 (hN k (le_of_not_gt hk)))

theorem no_external_sequence (hc : Crowded X) (hn : Nodec X)
    (u : ℕ → X) (a : X) (ht : Tendsto u atTop (𝓝 a))
    (hne : ∀ n, u n ≠ a) : False := by
  have hclosed := seq_range_closed hc hn u a ht hne
  have ha : a ∈ range u := hclosed.mem_of_tendsto ht (Eventually.of_forall (fun n => mem_range_self n))
  obtain ⟨n,he⟩ := ha
  exact hne n he

/-- Even Fréchet-Urysohn subspaces, not merely metrizable ones, are closed. -/
theorem frechet_subset_closed (hc : Crowded X) (hn : Nodec X)
    (S : Set X) [FrechetUrysohnSpace S] : IsClosed S := by
  classical
  have hsingle (x : S) : IsOpen ({x} : Set S) := by
    by_contra hnot
    have hcl : x ∈ closure ({x} : Set S)ᶜ := by
      rw [closure_compl]
      intro hx
      have he : interior ({x} : Set S) = {x} :=
        interior_subset.antisymm (singleton_subset_iff.mpr hx)
      exact hnot (he ▸ isOpen_interior)
    obtain ⟨u,hu,ht⟩ := mem_closure_iff_seq_limit.mp hcl
    have hconv : Tendsto (fun n => (u n : X)) atTop (𝓝 (x : X)) :=
      continuous_subtype_val.continuousAt.tendsto.comp ht
    exact no_external_sequence hc hn (fun n => (u n : X)) (x : X) hconv
      (fun n he => hu n (mem_singleton_iff.mpr (Subtype.ext he)))
  apply discrete_closed hc hn S
  intro x hx
  obtain ⟨U,hU,he⟩ := isOpen_induced_iff.mp (hsingle ⟨x,hx⟩)
  have hxU : x ∈ U := by
    change (⟨x,hx⟩ : S) ∈ Subtype.val ⁻¹' U
    rw [he]
    exact mem_singleton _
  refine ⟨U,hU,hxU,?_⟩
  intro y hy
  have hy' : (⟨y,hy.2⟩ : S) ∈ Subtype.val ⁻¹' U := hy.1
  rw [he] at hy'
  exact mem_singleton_iff.mpr (congrArg Subtype.val (mem_singleton_iff.mp hy'))

/-- Directly express the failure of the AP property for metrizable
(or even Frechet-Urysohn) witnesses; the existence of the countable
regular crowded nodec space is the cited van Douwen theorem. -/
theorem no_frechet_witness (hc : Crowded X) (hn : Nodec X) (x : X) :
    x ∈ closure ({x} : Set X)ᶜ ∧
    ¬ ∃ C : Set X, C ⊆ ({x} : Set X)ᶜ ∧
      FrechetUrysohnSpace C ∧ x ∈ closure C := by
  constructor
  · rw [closure_compl]
    intro hx
    have he : interior ({x} : Set X) = {x} :=
      interior_subset.antisymm (singleton_subset_iff.mpr hx)
    exact hc x (he ▸ isOpen_interior)
  · rintro ⟨C,hC,hF,hx⟩
    letI : FrechetUrysohnSpace C := hF
    have hclosed := frechet_subset_closed hc hn C
    rw [hclosed.closure_eq] at hx
    exact hC hx (mem_singleton x)

#print axioms discrete_closed
#print axioms seq_range_closed
#print axioms no_external_sequence
#print axioms frechet_subset_closed
#print axioms no_frechet_witness
end M1414
