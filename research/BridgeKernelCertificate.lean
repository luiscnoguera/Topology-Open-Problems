namespace BridgeKernelCertificate
open Set Filter Topology NetworkCompression

variable {X : Type*} [TopologicalSpace X]

/-- Exact P83 transfer for a closed k-network. -/
theorem checked_same (P : Set (Set X)) (hP : KNetwork P)
    (hclosed : ∀ A ∈ P, IsClosed A)
    (hp : ∀ x : X, {A ∈ P | x ∈ A}.Countable) :
    ∃ Q : Set (Set X), CSStar Q ∧ ∀ x : X, {A ∈ Q | x ∈ A}.Countable :=
  ⟨P, closed_network_csStar P hP hclosed, hp⟩

/-- Independent expected statement for the composed closure route. -/
theorem checked_closure (P : Set (Set X)) (hP : KNetwork P)
    (shrink : ∀ (x : X) (U : Set X), IsOpen U → x ∈ U →
       ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ closure V ⊆ U)
    (hc : ∀ x : X, {A ∈ closure '' P | x ∈ A}.Countable) :
    ∃ Q : Set (Set X), CSStar Q ∧ ∀ x : X, {A ∈ Q | x ∈ A}.Countable :=
  closure_compression P hP shrink hc

-- The theorem name is real, but the proof term cannot borrow closedness from Q.
set_option linter.unusedVariables false in
example (P Q : Set (Set X)) (hP : KNetwork P)
    (hp : ∀ x : X, {A ∈ P | x ∈ A}.Countable)
    (hclosed : ∀ A ∈ Q, IsClosed A) : True := by
  have used := hclosed
  have used' := hp
  fail_if_success
    have bad : ∃ R : Set (Set X), CSStar R ∧ ∀ x : X, {A ∈ R | x ∈ A}.Countable :=
      checked_same P hP used used'
  trivial

-- Countability before closing the network cannot stand in for the actual premise.
set_option linter.unusedVariables false in
example (P : Set (Set X)) (hP : KNetwork P)
    (shrink : ∀ (x : X) (U : Set X), IsOpen U → x ∈ U →
       ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ closure V ⊆ U)
    (hp : ∀ x : X, {A ∈ P | x ∈ A}.Countable) : True := by
  have used := hp
  fail_if_success
    have bad : ∃ R : Set (Set X), CSStar R ∧ ∀ x : X, {A ∈ R | x ∈ A}.Countable :=
      checked_closure P hP shrink used
  trivial

-- An audit must reject unapproved axioms even when elaboration succeeds.
axiom untrustedClaim : True
theorem checked_tainted : True := untrustedClaim

#print axioms checked_same
#print axioms checked_closure
#print axioms checked_tainted
end BridgeKernelCertificate
