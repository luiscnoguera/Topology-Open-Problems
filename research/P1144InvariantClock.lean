import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.Constructions

set_option autoImplicit false
set_option warningAsError true

namespace P1144InvariantClock
variable {A B T : Type*} [TopologicalSpace A] [TopologicalSpace B]

/-- Fiberwise inverse data give an ambient homeomorphism without moving
the label that chooses the switching times. -/
def fiberHomeomorph
    (f g : A × B → B) (hf : Continuous f) (hg : Continuous g)
    (left : ∀ a b, g (a, f (a, b)) = b)
    (right : ∀ a b, f (a, g (a, b)) = b) : Homeomorph (A × B) (A × B) where
  toEquiv := {
    toFun := fun p => (p.1, f p)
    invFun := fun p => (p.1, g p)
    left_inv := by rintro ⟨a,b⟩; exact Prod.ext rfl (left a b)
    right_inv := by rintro ⟨a,b⟩; exact Prod.ext rfl (right a b) }
  continuous_toFun := continuous_fst.prodMk hf
  continuous_invFun := continuous_fst.prodMk hg

theorem clock_invariant {S : Type*} (clock : A → S)
    (f g : A × B → B) (hf : Continuous f) (hg : Continuous g)
    (left : ∀ a b, g (a, f (a, b)) = b)
    (right : ∀ a b, f (a, g (a, b)) = b) (p : A × B) :
    clock ((fiberHomeomorph f g hf hg left right p).1) = clock p.1 := rfl

/-- Normalize each transport by the ambient homeomorphism at its start. -/
def transport (H : T → Homeomorph (A × B) (A × B))
    (s t : T) (p : A × B) : A × B := H t ((H s).symm p)

theorem transport_identity (H : T → Homeomorph (A × B) (A × B))
    (s : T) (p : A × B) : transport H s s p = p :=
  (H s).apply_symm_apply p

theorem transport_cocycle (H : T → Homeomorph (A × B) (A × B))
    (s r t : T) (p : A × B) :
    transport H r t (transport H s r p) = transport H s t p := by
  unfold transport
  rw [(H r).symm_apply_apply]

theorem transport_first (H : T → Homeomorph (A × B) (A × B))
    (h : ∀ t p, (H t p).1 = p.1) (s t : T) (p : A × B) :
    (transport H s t p).1 = p.1 := by
  change (H t ((H s).symm p)).1 = p.1
  rw [h]
  simpa only [(H s).apply_symm_apply] using (h s ((H s).symm p)).symm

#print axioms fiberHomeomorph
#print axioms clock_invariant
#print axioms transport_identity
#print axioms transport_cocycle
#print axioms transport_first

end P1144InvariantClock
