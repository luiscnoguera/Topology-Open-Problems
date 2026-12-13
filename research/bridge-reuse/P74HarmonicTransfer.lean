import RelationalCertificates

namespace HarmonicTransfer
open Set Topology TopologicalSpace FunctionCertificates FunctionCertificates.Concordance
universe u
variable {X Z : Type u} [TopologicalSpace X] [TopologicalSpace Z]

theorem generic_eval_membership (b : X)
    (hb : ∀ U : Set X, IsOpen U → b ∈ U → U = univ)
    (hZ : ¬ SierpinskiPair Z) (f : C(X,Z)) (W : Set Z) (hW : IsOpen W)
    (x : X) : f x ∈ W ↔ f b ∈ W := by
  have hs (V : Set Z) (hV : IsOpen V) (hv : f b ∈ V) : f x ∈ V := by
    change x ∈ f ⁻¹' V
    rw [hb _ (hV.preimage f.continuous) hv]
    exact mem_univ _
  exact ⟨fun hx => by
    by_contra hn
    exact hZ ⟨f x, f b, hs, W, hW, hx, hn⟩, hs W hW⟩

theorem generic_harmonic (b : X)
    (hb : ∀ U : Set X, IsOpen U → b ∈ U → U = univ)
    (hZ : ¬ SierpinskiPair Z) :
    coTopology X Z = isTopology X Z ∧ Concordant X Z := by
  have he : @Continuous (C(X,Z) × X) Z
      (@instTopologicalSpaceProd _ _ (coTopology X Z) inferInstance)
      inferInstance (fun z => z.1 z.2) := by
    letI : TopologicalSpace C(X,Z) := coTopology X Z
    apply continuous_def.mpr
    intro W hW
    have eq : (fun z : C(X,Z) × X => z.1 z.2) ⁻¹' W = coTest {b} W ×ˢ univ := by
      ext z
      change z.1 z.2 ∈ W ↔ z.1 ∈ coTest {b} W ∧ z.2 ∈ (univ : Set X)
      simp only [mem_univ, and_true]
      constructor
      · intro hz x hx
        simpa only [mem_singleton_iff.mp hx] using (generic_eval_membership b hb hZ z.1 W hW z.2).mp hz
      · intro hz
        exact (generic_eval_membership b hb hZ z.1 W hW z.2).mpr (hz (mem_singleton b))
    rw [eq]
    have hopen : IsOpen (coTest {b} W) :=
      isOpen_generateFrom_of_mem ⟨{b}, W, isCompact_singleton, hW, rfl⟩
    exact hopen.prod isOpen_univ
  have h1 : splitTopology X Z ≤ isTopology X Z := split_finest _ isbell_splitting
  have h2 : isTopology X Z ≤ coTopology X Z := is_finer_co
  have h3 : coTopology X Z ≤ splitTopology X Z := split_le_conjoining _ he
  exact ⟨le_antisymm (h3.trans h1) h2, le_antisymm (h2.trans h3) h1⟩

theorem P74_universal_detection (hX : ¬ Consonant X) :
    (∀ (Y : Type u) [TopologicalSpace Y],
      (coTopology Y Z = isTopology Y Z ∧ Concordant Y Z) → Consonant Y) ↔
      SierpinskiPair Z := by
  constructor
  · intro h
    by_contra hn
    have hh : coTopology (GenericExtension.Space X) Z =
        isTopology (GenericExtension.Space X) Z ∧ Concordant (GenericExtension.Space X) Z :=
      generic_harmonic GenericExtension.point GenericExtension.generic hn
    exact hX (consonant_open_embedding GenericExtension.add GenericExtension.add_embedding (h _ hh))
  · rintro ⟨p,q,hpq,W,hW,hp,hq⟩ Y _ hY
    exact (sierpinski_topology_detector p q hpq W hW hp hq).mp hY.1

#print axioms generic_eval_membership
#print axioms generic_harmonic
#print axioms P74_universal_detection
end HarmonicTransfer
