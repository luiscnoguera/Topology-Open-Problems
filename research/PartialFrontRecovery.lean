import P92FiniteLiftCompression
import Mathlib

namespace PartialFrontRecovery
open Set Filter Topology WeakBaseTransfer FiniteLiftCompression
universe u v w

/-- Countably many marked arms can be repaired using the actual CP ranks.
No assumptions on unmarked arms beyond the CP condition are removed. -/
theorem repair_countable_exceptions {A : Type u} (B : A → Set ℕ)
    (hinf : ∀ a, (B a).Infinite)
    (hcp : ∀ g : A → ℕ, ∃ E : ℕ → Set ℕ, Antitone E ∧
      (∀ a, (B a \ E (g a)).Finite) ∧
      (∀ a, ∃ m, (B a ∩ E m).Finite))
    (F : A → Set ℕ) (hf : ∀ a, (F a).Finite)
    (C : Set A) (r : C ↪ ℕ) :
    ∃ S : Set ℕ, (∀ a, (S ∩ B a).Finite) ∧
      ∀ a ∈ C, (S ∩ (B a \ F a)).Nonempty := by
  classical
  let g (a : A) : ℕ := if h : a ∈ C then r ⟨a,h⟩ else 0
  obtain ⟨E,hE,hcof,hfin⟩ := hcp g
  have hp : ∀ a : C, ∃ x, x ∈ B a.val ∧ x ∈ E (r a) ∧ x ∉ F a.val := by
    intro a
    have hd : ((B a.val \ E (g a.val)) ∪ F a.val).Finite :=
      (hcof a.val).union (hf a.val)
    obtain ⟨x,hx⟩ := ((hinf a.val).diff hd).nonempty
    refine ⟨x,hx.1,?_,fun h => hx.2 (Or.inr h)⟩
    have he : g a.val = r a := by simp [g,a.property]
    rw [← he]
    by_contra hn
    exact hx.2 (Or.inl ⟨hx.1,hn⟩)
  choose p hp using hp
  refine ⟨range p,?_,?_⟩
  · intro a
    obtain ⟨m,hm⟩ := hfin a
    have hsmall : {c : C | r c < m}.Finite :=
      (finite_lt_nat m).preimage_embedding r
    apply ((hsmall.image p).union hm).subset
    rintro x ⟨⟨c,rfl⟩,hx⟩
    by_cases hc : r c < m
    · exact Or.inl ⟨c,hc,rfl⟩
    · exact Or.inr ⟨hx,hE (Nat.le_of_not_gt hc) (hp c).2.1⟩
  · intro a ha
    exact ⟨p ⟨a,ha⟩,⟨⟨⟨a,ha⟩,rfl⟩,(hp ⟨a,ha⟩).1,(hp ⟨a,ha⟩).2.2⟩⟩

/-- Finite-center obstruction in an actual product cover. The compactification
and FIP existence of the point p are separate written arguments. -/
theorem support_filter_no_finite_star {X : Type u} {K : Type v} {I : Type w}
    (e : X → K) (p : K) (A : I → Set X) (V : I → Set K)
    (hcover : ∀ x, ∃ i, x ∈ A i) (hp : ∀ i, p ∈ V i)
    (hdis : ∀ i x, x ∈ A i → e x ∉ V i)
    (hdir : ∀ B : Finset X, ∃ x, ∀ i, x ∈ A i → ∀ b ∈ B, b ∈ A i)
    (F : Finset (X × X)) :
    let U : Set (Set (X × K)) :=
      {univ ×ˢ ({p} : Set K)ᶜ} ∪ range (fun i => A i ×ˢ V i)
    (∀ z : X × K, ∃ O ∈ U, z ∈ O) ∧
    ∃ x : X, ∀ O ∈ U, (x,p) ∈ O →
      ∀ q ∈ F, (q.1,e q.2) ∉ O := by
  classical
  dsimp only
  constructor
  · rintro ⟨x,z⟩
    by_cases hz : z = p
    · subst z
      obtain ⟨i,hi⟩ := hcover x
      exact ⟨A i ×ˢ V i,Or.inr ⟨i,rfl⟩,hi,hp i⟩
    · exact ⟨univ ×ˢ ({p} : Set K)ᶜ,Or.inl rfl,mem_univ _,hz⟩
  · obtain ⟨x,hx⟩ := hdir (F.image Prod.snd)
    refine ⟨x,?_⟩
    intro O hO hxO q hq hmem
    rcases hO with hO|⟨i,rfl⟩
    · have he : O = univ ×ˢ ({p} : Set K)ᶜ := hO
      rw [he] at hxO
      exact hxO.2 rfl
    · exact hdis i q.2 (hx i hxO.1 q.2 (Finset.mem_image.mpr ⟨q,hq,rfl⟩)) hmem.2

section CompactLift
variable {X : Type u} [TopologicalSpace X] [CompactSpace X]
variable {Y : Type v} [TopologicalSpace Y] [T2Space Y]

/-- A countable sequence of closed neighborhoods isolating x only INSIDE
its fiber suffices for a fixed lift witness in a compact source. -/
theorem compact_relative_lift (f : X → Y) (hf : Continuous f)
    (hop : IsOpenMap f) (x : X) (C : ℕ → Set X)
    (hc : ∀ n, IsClosed (C n)) (hCn : ∀ n, x ∈ interior (C n))
    (hanti : Antitone C)
    (hiso : ∀ z, f z = f x → (∀ n, z ∈ C n) → z = x)
    (g : ℕ → Y) (hg : Tendsto g atTop (𝓝 (f x))) :
    ∃ h : ℕ → X, Tendsto h atTop (𝓝 x) ∧ ∀ n, ∃ m, f (h n) = g m := by
  classical
  have hchoose : ∀ n, ∃ m ≥ n, ∃ z ∈ C n, f z = g m := by
    intro n
    have ho := hop _ (isOpen_interior : IsOpen (interior (C n)))
    have hm : f x ∈ f '' interior (C n) := ⟨x,hCn n,rfl⟩
    obtain ⟨N,hN⟩ := eventually_atTop.mp (tendsto_nhds.mp hg _ ho hm)
    obtain ⟨z,hz,hfz⟩ := hN (max N n) (le_max_left _ _)
    exact ⟨max N n,le_max_right _ _,z,interior_subset hz,hfz⟩
  choose m hm h hh hmap using hchoose
  have hmt : Tendsto m atTop atTop := tendsto_atTop.mpr fun n =>
    eventually_atTop.mpr ⟨n,fun k hk => hk.trans (hm k)⟩
  have hfg : Tendsto (f ∘ h) atTop (𝓝 (f x)) := by
    have he : f ∘ h = g ∘ m := funext hmap
    rw [he]
    exact hg.comp hmt
  refine ⟨h,tendsto_nhds_of_unique_mapClusterPt ?_,fun n => ⟨m n,hmap n⟩⟩
  intro z hz
  have hzC : ∀ n, z ∈ C n := by
    intro n
    have he : C n ∈ map h atTop := by
      change ∀ᶠ k in atTop, h k ∈ C n
      exact eventually_atTop.mpr ⟨n,fun k hk => hanti hk (hh k)⟩
    have hzcl : z ∈ closure (C n) := hz.clusterPt.mem_closure_of_mem (C n) he
    simpa only [(hc n).closure_eq] using hzcl
  have heq : f z = f x := by
    by_cases hn : f z = f x
    · exact hn
    · have hcl : ClusterPt (f z) (𝓝 (f x)) :=
        (hz.continuousAt_comp hf.continuousAt).clusterPt.mono hfg
      have hd : Disjoint (𝓝 (f z)) (𝓝 (f x)) := disjoint_nhds_nhds.mpr hn
      exact False.elim (hcl.ne (disjoint_iff.mp hd))
  exact hiso z heq hzC

variable [T2Space X] in
theorem compact_relative_weak_base (B : CountableWeakBase X)
    (f : X → Y) (hf : Continuous f) (hop : IsOpenMap f)
    (hq : ∀ U : Set Y, IsOpen U ↔ IsOpen (f ⁻¹' U))
    (x : Y → X) (hx : ∀ y, f (x y) = y)
    (C : Y → ℕ → Set X) (hc : ∀ y n, IsClosed (C y n))
    (hi : ∀ y n, x y ∈ interior (C y n))
    (ha : ∀ y, Antitone (C y))
    (hs : ∀ y z, f z = y → (∀ n, z ∈ C y n) → z = x y) :
    Nonempty (CountableWeakBase Y) := by
  classical
  refine ⟨finiteLiftWeakBase B f hf hq (fun y => {x y}) ?_ ?_⟩
  · intro y z hz
    have he : z = x y := Finset.mem_singleton.mp hz
    exact he ▸ hx y
  · intro y g hg
    have hg' : Tendsto g atTop (𝓝 (f (x y))) := by rwa [hx]
    obtain ⟨h,hh,hm⟩ := compact_relative_lift f hf hop (x y) (C y)
      (hc y) (hi y) (ha y) (fun z he h => hs y z (he.trans (hx y)) h) g hg'
    exact ⟨x y,Finset.mem_singleton.mpr rfl,h,hh,hm⟩
end CompactLift

/-- Binary incidence recovery in the published normal extent bound.
Normality supplies the separating opens in the written proof. -/
theorem binary_extent_code {I : Type u} {X : Type v}
    (C D : I → Set X) (s : ℕ → X)
    (hd : ∀ i, Disjoint (C i) (D i))
    (hhit : ∀ i j, i ≠ j → ∃ n, s n ∈ C i ∧ s n ∈ D j) :
    ∃ code : I → Set ℕ, Function.Injective code := by
  refine ⟨fun i => {n | s n ∈ D i},?_⟩
  intro i j he
  by_contra hn
  obtain ⟨n,hC,hD⟩ := hhit i j hn
  change ({k | s k ∈ D i} : Set ℕ) = {k | s k ∈ D j} at he
  have hDi : s n ∈ D i := by
    change n ∈ ({k | s k ∈ D i} : Set ℕ)
    rw [he]
    exact hD
  exact Set.disjoint_left.mp (hd i) hC hDi

#print axioms repair_countable_exceptions
#print axioms support_filter_no_finite_star
#print axioms compact_relative_lift
#print axioms compact_relative_weak_base
#print axioms binary_extent_code
end PartialFrontRecovery
