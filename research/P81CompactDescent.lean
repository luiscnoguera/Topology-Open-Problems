import Mathlib

namespace P81CompactDescent
open Set Topology TopologicalSpace

variable {L X P : Type} [TopologicalSpace L] [TopologicalSpace X] [TopologicalSpace P]

theorem quotient_compact_descent [CompactSpace P] (p : L → X)
    (hq : IsQuotientMap p) (g : P → C(X,ℝ))
    (hF : Continuous (fun z : P × L => g z.1 (p z.2))) :
    Continuous (fun z : P × X => g z.1 z.2) := by
  apply continuous_def.mpr
  intro W hW
  apply isOpen_iff_mem_nhds.mpr
  rintro ⟨t,x⟩ hx
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hW (g t x) hx
  obtain ⟨l,hl⟩ := hq.surjective x
  have htcont : Continuous (fun s : P => g s x) := by
    have h := hF.comp (continuous_id.prodMk (continuous_const (y:=l)))
    simpa only [Function.comp_apply,hl] using h
  let A : Set X := {y | ∀ s : P, dist (g s y) (g s x) < ε/2}
  have hpre : IsOpen (p ⁻¹' A) := by
    apply isOpen_iff_mem_nhds.mpr
    intro a ha
    let O : Set (P × L) := {z | dist (g z.1 (p z.2)) (g z.1 x) < ε/2}
    have ho : IsOpen O := isOpen_lt (hF.dist (htcont.comp continuous_fst)) continuous_const
    have hprod : (univ : Set P) ×ˢ ({a} : Set L) ⊆ O := by
      rintro ⟨s,b⟩ ⟨_,hb⟩
      have he : b = a := mem_singleton_iff.mp hb
      subst b
      exact ha s
    obtain ⟨U,V,hU,hV,hPU,hAV,hUV⟩ :=
      generalized_tube_lemma isCompact_univ isCompact_singleton ho hprod
    apply Filter.mem_of_superset (hV.mem_nhds (hAV (mem_singleton a)))
    intro b hb s
    exact hUV ⟨hPU (mem_univ s),hb⟩
  have hA : IsOpen A := hq.isOpen_preimage.mp hpre
  have hxA : x ∈ A := by
    intro s
    change dist (g s x) (g s x) < ε/2
    rw [dist_self]
    linarith
  let N : Set P := (fun s : P => g s x) ⁻¹' Metric.ball (g t x) (ε/2)
  have hN : IsOpen N := Metric.isOpen_ball.preimage htcont
  have htN : t ∈ N := Metric.mem_ball_self (by linarith)
  apply Filter.mem_of_superset
    ((hN.prod hA).mem_nhds (show (t,x) ∈ N ×ˢ A from ⟨htN,hxA⟩))
  rintro ⟨s,y⟩ ⟨hsN,hyA⟩
  apply hball
  have h1 := hyA s
  have h2 : dist (g s x) (g t x) < ε/2 := Metric.mem_ball.mp hsN
  exact Metric.mem_ball.mpr ((dist_triangle (g s y) (g s x) (g t x)).trans_lt
    (by linarith))

#print axioms quotient_compact_descent
end P81CompactDescent
