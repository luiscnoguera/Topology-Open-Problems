import Mathlib

open Set Filter Topology TopologicalSpace

namespace M1492Full

abbrev I := Set.Icc (0 : ℝ) 1
abbrev Code := ℕ → ℕ → I

def orbit {X : Type*} (T : X → X) (u : ℕ → X → I) (x : X) : Code :=
  fun t n => u n ((T^[t]) x)

def shift (z : Code) : Code := fun t n => z (t+1) n

theorem shift_cont : Continuous shift := by
  exact continuous_pi (fun t => continuous_pi (fun n =>
    (continuous_apply n).comp (continuous_apply (t+1))))

def Realizable {X : Type*} (T : X → X) : Prop :=
  ∃ m : MetricSpace X, letI := m; CompactSpace X ∧ Continuous T

/-- The criterion uses scalar observations and convergence of real coordinates.
No topology or metric on X is included in the right hand side. -/
def ObservationTest {X : Type*} (T : X → X) : Prop :=
  ∃ u : ℕ → X → I,
    (∀ x y, (∀ n, u n x = u n y) → x = y) ∧
    (∀ (s : ℕ → X) (a : Code),
      (∀ t n, Tendsto (fun k => orbit T u (s k) t n) atTop (𝓝 (a t n))) →
      ∃ x, orbit T u x = a)

theorem closed_range_of_test {X : Type*} (T : X → X) (u : ℕ → X → I)
    (h : ∀ (s : ℕ → X) (a : Code),
      (∀ t n, Tendsto (fun k => orbit T u (s k) t n) atTop (𝓝 (a t n))) →
      ∃ x, orbit T u x = a) :
    IsClosed (range (orbit T u)) := by
  classical
  apply isSeqClosed_iff_isClosed.mp
  intro a ha
  obtain ⟨s, hs, ht⟩ := ha
  choose x hx using hs
  have heq : (fun k => orbit T u (x k)) = s := funext hx
  apply h x a
  intro t n
  have h1 : Tendsto (fun k => orbit T u (x k)) atTop (𝓝 a) := by
    rw [heq]
    exact ht
  exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h1 t) n

theorem test_suffices {X : Type*} (T : X → X) (h : ObservationTest T) :
    Realizable T := by
  obtain ⟨u, hu, hlim⟩ := h
  let e := orbit T u
  have hi : Function.Injective e := by
    intro x y hxy
    apply hu x y
    intro n
    simpa [e, orbit] using congrFun (congrFun hxy 0) n
  have hc : IsClosed (range e) := closed_range_of_test T u hlim
  letI : TopologicalSpace X := TopologicalSpace.induced e inferInstance
  have he : IsEmbedding e := ⟨⟨rfl⟩, hi⟩
  letI : MetrizableSpace X := he.metrizableSpace
  letI : CompactSpace X := ⟨by
    apply he.isCompact_iff.mpr
    simpa only [image_univ] using hc.isCompact⟩
  have hT : Continuous T := by
    apply he.isInducing.continuous_iff.mpr
    have h : e ∘ T = shift ∘ e := by
      funext x t n
      simp [e, orbit, shift, Function.iterate_succ_apply]
    rw [h]
    exact shift_cont.comp he.continuous
  let m : MetricSpace X := metrizableSpaceMetric X
  exact ⟨m, inferInstance, hT⟩

theorem test_necessary {X : Type*} (T : X → X) (h : Realizable T) :
    ObservationTest T := by
  classical
  obtain ⟨m, hm⟩ := h
  letI : MetricSpace X := m
  letI : CompactSpace X := hm.1
  have hT : Continuous T := hm.2
  by_cases hne : Nonempty X
  · letI : Nonempty X := hne
    let d := denseSeq X
    have hd : DenseRange d := denseRange_denseSeq X
    let u : ℕ → X → I := fun n x =>
      ⟨min 1 (dist x (d n)), ⟨le_min (by norm_num) dist_nonneg, min_le_left _ _⟩⟩
    refine ⟨u, ?_, ?_⟩
    · intro x y hxy
      by_contra hneq
      have hp : 0 < dist x y := dist_pos.mpr hneq
      have hr : 0 < min (1/2 : ℝ) (dist x y / 3) :=
        lt_min (by norm_num) (by linarith)
      obtain ⟨n, hn⟩ := Metric.denseRange_iff.mp hd x _ hr
      have ha : dist x (d n) < 1 := by
        linarith [lt_of_lt_of_le hn (min_le_left _ _)]
      have hb : dist x (d n) < dist x y / 3 :=
        lt_of_lt_of_le hn (min_le_right _ _)
      have heq := congrArg Subtype.val (hxy n)
      change min 1 (dist x (d n)) = min 1 (dist y (d n)) at heq
      rw [min_eq_right (le_of_lt ha)] at heq
      have hyl : dist x (d n) < dist y (d n) := by
        have ht := dist_triangle x (d n) y
        rw [dist_comm (d n) y] at ht
        linarith
      exact (ne_of_lt (lt_min ha hyl)) heq
    · intro s a hs
      have hu : ∀ n, Continuous (u n) := by
        intro n
        exact (continuous_const.min (continuous_id.dist continuous_const)).subtype_mk _
      have he : Continuous (orbit T u) := by
        exact continuous_pi (fun t => continuous_pi (fun n =>
          (hu n).comp (hT.iterate t)))
      have hc : IsClosed (range (orbit T u)) := (isCompact_range he).isClosed
      have ht : Tendsto (fun k => orbit T u (s k)) atTop (𝓝 a) :=
        tendsto_pi_nhds.mpr (fun t => tendsto_pi_nhds.mpr (hs t))
      exact hc.mem_of_tendsto ht (Eventually.of_forall (fun k => ⟨s k, rfl⟩))
  · letI : IsEmpty X := not_nonempty_iff.mp hne
    exact ⟨fun _ x => isEmptyElim x, fun x => isEmptyElim x, fun s => isEmptyElim (s 0)⟩

theorem m1492_book {X : Type*} (T : X → X) :
    Realizable T ↔ ObservationTest T :=
  ⟨test_necessary T, test_suffices T⟩

end M1492Full

#print axioms M1492Full.m1492_book
#print axioms M1492Full.test_necessary
#print axioms M1492Full.test_suffices
