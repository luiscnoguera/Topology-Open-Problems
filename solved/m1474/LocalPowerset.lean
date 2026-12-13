import Mathlib
open Set
namespace LocalPowerset

def CarrierUnion {ι X : Type*} (P : ι → Set X) (I : Set ι) : Set X :=
  {x | ∃ i ∈ I, x ∈ P i}

theorem inclusionPreserved {ι X : Type*} (P : ι → Set X) (I J : Set ι)
    (hIJ : I ⊆ J) : CarrierUnion P I ⊆ CarrierUnion P J := by
  rintro x ⟨i,hi,hx⟩
  exact ⟨i,hIJ hi,hx⟩

theorem labelReflection {ι X : Type*} (P : ι → Set X)
    (hd : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (R : X → X → Prop)
    (hw : ∀ i, ∃ x ∈ P i, ∀ y, R x y →
      (∀ j, y ∉ P j) ∨ y ∈ P i)
    (I J : Set ι)
    (hmap : ∀ x ∈ CarrierUnion P I, ∃ y ∈ CarrierUnion P J, R x y) :
    I ⊆ J := by
  intro i hi
  obtain ⟨x,hx,hR⟩ := hw i
  obtain ⟨y,hy,hr⟩ := hmap x ⟨i,hi,hx⟩
  obtain ⟨j,hj,hyj⟩ := hy
  rcases hR y hr with hout | hyi
  · exact (hout j hyj).elim
  · by_contra hni
    have hne : i ≠ j := by
      intro he
      exact hni (he.symm ▸ hj)
    exact Set.disjoint_left.mp (hd i j hne) hyi hyj

theorem badSetObstruction {X Y : Type*} (D B : Set X) (T : Set Y)
    (h : X → Y) (hx : ∃ x ∈ B, x ∉ D ∨ h x ∉ T) :
    ¬ (B ⊆ D ∧ MapsTo h B T) := by
  rintro ⟨hD,hT⟩
  obtain ⟨x,hxB,hbad⟩ := hx
  rcases hbad with h1 | h2
  · exact h1 (hD hxB)
  · exact h2 (hT hxB)

end LocalPowerset

#print axioms LocalPowerset.inclusionPreserved
#print axioms LocalPowerset.labelReflection
#print axioms LocalPowerset.badSetObstruction
