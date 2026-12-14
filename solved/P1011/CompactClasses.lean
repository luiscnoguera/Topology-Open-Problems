import SourceOrbits

open Set Filter Topology

namespace RosenthalAudit

def SequentialBaireOne {P : Type*} [TopologicalSpace P] (f : P → ℝ) : Prop :=
  ∃ u : ℕ → P → ℝ, (∀ n, Continuous (u n)) ∧
    ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (f x))

theorem sparse_baire_one {P : Type*} [MetricSpace P] (f : P → ℝ)
    (hs : {x | f x ≠ 0}.Subsingleton) : SequentialBaireOne f := by
  classical
  by_cases he : ∃ a, f a ≠ 0
  · obtain ⟨a, ha⟩ := he
    let u (n : ℕ) (x : P) : ℝ := f a * max 0 (1 - (n : ℝ) * dist x a)
    refine ⟨u, fun n => ?_, fun x => ?_⟩
    · dsimp [u]
      fun_prop
    · by_cases hxa : x = a
      · subst x
        simp [u]
      · have hf : f x = 0 := by
          by_contra hn
          exact hxa (hs hn ha)
        have hd : 0 < dist x a := dist_pos.mpr hxa
        obtain ⟨N, hN⟩ := exists_nat_ge ((1 : ℝ) / dist x a)
        rw [hf]
        apply (tendsto_const_nhds :
          Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)).congr'
        change ∀ᶠ n : ℕ in atTop, 0 = u n x
        rw [eventually_atTop]
        refine ⟨N, fun n hn => ?_⟩
        have hle : (1 : ℝ) / dist x a ≤ (n : ℝ) :=
          hN.trans (by exact_mod_cast hn)
        have hp := (div_le_iff₀ hd).mp hle
        simp [u, max_eq_left (show 1 - (n : ℝ) * dist x a ≤ 0 by linarith)]
  · refine ⟨fun _ _ => 0, fun _ => continuous_const, fun x => ?_⟩
    have hx : f x = 0 := by
      exact not_ne_iff.mp (fun hn => he ⟨x, hn⟩)
    rw [hx]
    exact tendsto_const_nhds

theorem dense_samples {P : Type*} [TopologicalSpace P]
    (d : ℕ → P) (hd : DenseRange d) {u v : P → ℝ}
    (hu : Continuous u) (hv : Continuous v) (h : ∀ n, u (d n) = v (d n)) :
    u = v := by
  funext x
  have hx : x ∈ closure (range d) := hd x
  have hs : range d ⊆ {z | u z = v z} := by rintro _ ⟨n, rfl⟩; exact h n
  exact closure_minimal hs (isClosed_eq hu hv) hx

theorem real_matrix_code :
    ∃ en : (ℕ → ℕ → ℝ) → (ℕ → Bool), Function.Injective en := by
  classical
  obtain ⟨q, hq⟩ := exists_surjective_nat ℚ
  let en (a : ℕ → ℕ → ℝ) (k : ℕ) : Bool :=
    let p := Nat.pairEquiv.symm k
    let ij := Nat.pairEquiv.symm p.1
    decide ((q p.2 : ℝ) < a ij.1 ij.2)
  refine ⟨en, ?_⟩
  intro a b hab
  funext i j
  have hc (r : ℚ) : ((r : ℝ) < a i j) ↔ ((r : ℝ) < b i j) := by
    obtain ⟨k, rfl⟩ := hq r
    have hh := congrFun hab (Nat.pairEquiv (Nat.pairEquiv (i,j), k))
    simpa [en] using hh
  rcases lt_trichotomy (a i j) (b i j) with h | h | h
  · obtain ⟨r, hr₁, hr₂⟩ := exists_rat_btwn h
    exact (not_lt_of_ge hr₁.le ((hc r).mpr hr₂)).elim
  · exact h
  · obtain ⟨r, hr₁, hr₂⟩ := exists_rat_btwn h
    exact (not_lt_of_ge hr₁.le ((hc r).mp hr₂)).elim

theorem baire_one_code {P : Type*} [TopologicalSpace P]
    (d : ℕ → P) (hd : DenseRange d) :
    ∃ en : { f : P → ℝ // SequentialBaireOne f } → (ℕ → Bool),
      Function.Injective en := by
  classical
  obtain ⟨en, hen⟩ := real_matrix_code
  let u (f : { f : P → ℝ // SequentialBaireOne f }) := Classical.choose f.property
  have hu (f : { f : P → ℝ // SequentialBaireOne f }) :
      (∀ n, Continuous (u f n)) ∧ ∀ x, Tendsto (fun n => u f n x) atTop (𝓝 (f.val x)) :=
    Classical.choose_spec f.property
  refine ⟨fun f => en (fun i j => u f i (d j)), ?_⟩
  intro f g h
  have hh := hen h
  have he (i : ℕ) : u f i = u g i := dense_samples d hd ((hu f).1 i) ((hu g).1 i)
    (fun j => congrFun (congrFun hh i) j)
  apply Subtype.ext
  funext x
  apply tendsto_nhds_unique ((hu f).2 x)
  have he' : (fun n => u f n x) = (fun n => u g n x) := funext (fun n => congrFun (he n) x)
  rw [he']
  exact (hu g).2 x

universe u v

def HasRosenthalRepresentation (K : Type u) [TopologicalSpace K] : Prop :=
  ∃ (P : Type v) (t : TopologicalSpace P), @PolishSpace P t ∧
    ∃ f : K → P → ℝ, IsEmbedding f ∧
      ∀ x, @SequentialBaireOne P t (f x)

theorem no_representation_of_no_binary_code {K : Type u} [TopologicalSpace K]
    (h : ¬ ∃ f : K → (ℕ → Bool), Function.Injective f) :
    ¬ HasRosenthalRepresentation.{u,v} K := by
  rintro ⟨P, t, hp, f, hf, hB⟩
  letI : TopologicalSpace P := t
  letI : PolishSpace P := hp
  classical
  by_cases hm : Nonempty P
  · letI := hm
    obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq P
    obtain ⟨en, hen⟩ := baire_one_code d hd
    refine h ⟨fun x => en ⟨f x, hB x⟩, fun a b he => ?_⟩
    exact hf.injective (congrArg Subtype.val (hen he))
  · refine h ⟨fun _ _ => false, fun a b _ => hf.injective ?_⟩
    funext x
    exact False.elim (hm ⟨x⟩)

theorem sparse_representation {K : Type u} [TopologicalSpace K] [CompactSpace K]
    {P : Type v} [TopologicalSpace P] [PolishSpace P] {J : Type*}
    (e : J ≃ P) (F : K → J → ℝ) (hF : IsEmbedding F)
    (hS : ∀ x, {j | F x j ≠ 0}.Subsingleton) :
    HasRosenthalRepresentation.{u,v} K := by
  let G (x : K) (p : P) := F x (e.symm p)
  have hc : Continuous G := continuous_pi (fun p =>
    (continuous_apply (e.symm p)).comp hF.continuous)
  have hi : Function.Injective G := by
    intro x y h
    apply hF.injective
    funext j
    simpa [G] using congrFun h (e j)
  refine ⟨P, inferInstance, inferInstance, G, (hc.isClosedEmbedding hi).isEmbedding, ?_⟩
  intro x
  letI : MetricSpace P := TopologicalSpace.metrizableSpaceMetric P
  apply sparse_baire_one
  intro p hp q hq
  apply e.symm.injective
  exact hS x hp hq

end RosenthalAudit

open Set Topology Filter
namespace P1011CompactClasses
open MatrixUnitCube PartialPermutationCube

abbrev WitnessS := PartialPermutationCube.Space Index
abbrev WitnessC := PartialPermutationCube.Central Index

def PFSupport {J : Type*} (f : J → ℝ) (B : ℕ → Set J) : Prop :=
  ∀ j, ∃ n, j ∈ B n ∧ {i | i ∈ B n ∧ f i ≠ 0}.Finite

theorem countable_support_of_levels {J : Type*} (f : J → ℝ) (B : ℕ → Set J)
    (h : PFSupport f B) : {i | f i ≠ 0}.Countable := by
  classical
  let V (n : ℕ) : Set J := {i | i ∈ B n ∧ f i ≠ 0}
  let W (n : ℕ) : Set J := if (V n).Finite then V n else ∅
  have hW (n : ℕ) : (W n).Countable := by
    by_cases hn : (V n).Finite
    · simpa [W, hn] using hn.countable
    · simp [W, hn]
  apply (Set.countable_iUnion hW).mono
  intro j hj
  obtain ⟨n, hjn, hn⟩ := h j
  exact mem_iUnion.mpr ⟨n, by simpa [W, show (V n).Finite from hn, V] using And.intro hjn hj⟩

theorem no_level_embedding {J : Type*} (f : WitnessS → J → ℝ)
    (hf : Continuous f) (hi : Function.Injective f) (B : ℕ → Set J)
    (h : ∀ x, PFSupport (f x) B) : False :=
  no_sigma_embedding f hf hi (fun x => countable_support_of_levels (f x) B (h x))

theorem central_level_embedding (i₀ : Index) :
    ∃ f : WitnessC → Option (Index × Bool) → ℝ,
      IsClosedEmbedding f ∧ ∀ x, {i | f x i ≠ 0}.Finite := by
  obtain ⟨f, hf, h⟩ := central_sigma_embedding i₀
  exact ⟨f, hf, fun x => (h x).finite⟩

def StrongCoordinateCode (X : Type) [TopologicalSpace X] : Prop :=
  ∃ (J : Type) (f : X → J → ℝ) (B : ℕ → Set J),
    Continuous f ∧ Function.Injective f ∧ (∀ j, ∃ n, j ∈ B n) ∧
      ∀ x n, {i | i ∈ B n ∧ f x i ≠ 0}.Finite

def WeakCoordinateCode (X : Type) [TopologicalSpace X] : Prop :=
  ∃ (J : Type) (f : X → J → ℝ) (B : ℕ → Set J),
    Continuous f ∧ Function.Injective f ∧ ∀ x, PFSupport (f x) B

theorem strong_to_weak {X : Type} [TopologicalSpace X] :
    StrongCoordinateCode X → WeakCoordinateCode X := by
  rintro ⟨J, f, B, hc, hi, hcover, hfin⟩
  refine ⟨J, f, B, hc, hi, fun x j => ?_⟩
  obtain ⟨n, hn⟩ := hcover j
  exact ⟨n, hn, hfin x n⟩

theorem P1011d_Gulko_coordinates (i₀ : Index) :
    WeakCoordinateCode WitnessC ∧ ¬ WeakCoordinateCode WitnessS := by
  constructor
  · obtain ⟨f, hf, hfin⟩ := central_level_embedding i₀
    refine ⟨_, f, fun _ => univ, hf.continuous, hf.injective, fun x j => ⟨0, mem_univ j, ?_⟩⟩
    simpa using hfin x
  · rintro ⟨J, f, B, hc, hi, h⟩
    exact no_level_embedding f hc hi B h

theorem P1011d_Eberlein_coordinates (i₀ : Index) :
    StrongCoordinateCode WitnessC ∧ ¬ StrongCoordinateCode WitnessS := by
  constructor
  · obtain ⟨f, hf, hfin⟩ := central_level_embedding i₀
    refine ⟨_, f, fun _ => univ, hf.continuous, hf.injective, fun j => ⟨0, mem_univ j⟩,
      fun x _ => ?_⟩
    simpa using hfin x
  · exact fun h => (P1011d_Gulko_coordinates i₀).2 (strong_to_weak h)

 
def indexSumEquiv : Option (Index × Bool) ≃ PUnit ⊕ (Index × Bool) where
  toFun
    | none => Sum.inl PUnit.unit
    | some x => Sum.inr x
  invFun
    | Sum.inl _ => none
    | Sum.inr x => some x
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x with
    | inl u => cases u; rfl
    | inr _ => rfl

universe v

theorem P1011d_Rosenthal (i₀ : Index) :
    RosenthalAudit.HasRosenthalRepresentation.{0,0} WitnessC ∧
      ¬ RosenthalAudit.HasRosenthalRepresentation.{0,v} WitnessS := by
  have hClosed : IsClosed {x : WitnessS | ∀ e : InverseFiber.Idem WitnessS,
      x * e.val = e.val * x} := by
    have he : {x : WitnessS | ∀ e : InverseFiber.Idem WitnessS, x * e.val = e.val * x} =
        {x | x*x=x} := Set.ext (fun x => central_iff x)
    rw [he]
    exact isClosed_eq (continuous_id.mul continuous_id) continuous_id
  letI : CompactSpace WitnessC := isCompact_iff_compactSpace.mp hClosed.isCompact
  obtain ⟨F, hF, hs⟩ := central_sigma_embedding i₀
  exact ⟨RosenthalAudit.sparse_representation indexSumEquiv F hF.isEmbedding hs,
    RosenthalAudit.no_representation_of_no_binary_code no_real_code⟩

#print axioms countable_support_of_levels
#print axioms no_level_embedding
#print axioms central_level_embedding
#print axioms RosenthalAudit.sparse_baire_one
#print axioms RosenthalAudit.sparse_representation
#print axioms RosenthalAudit.no_representation_of_no_binary_code
#print axioms P1011d_Eberlein_coordinates
#print axioms P1011d_Gulko_coordinates
#print axioms P1011d_Rosenthal

end P1011CompactClasses
