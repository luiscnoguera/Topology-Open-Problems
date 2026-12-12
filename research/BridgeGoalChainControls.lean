open Set Filter Topology
namespace BridgeGoalChainControls

-- A proof of a sibling with the wrong witness must not certify the conjunction.
set_option linter.unusedVariables false in
example {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {f g : X → Y} {A : Set X} (hA : IsCompact A) (hf : Continuous f) : True := by
  fail_if_success have : IsClosed (f '' A) ∧ IsClosed (g '' A) := by bridge_search
  trivial

-- Hausdorffness of the domain does not replace Hausdorffness of the codomain.
set_option linter.unusedVariables false in
example {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X]
    {f : X → Y} {A : Set X} (hA : IsCompact A) (hf : Continuous f) : True := by
  fail_if_success have : IsClosed (f '' A) := by bridge_search
  trivial

-- The locally finite family must be the actual family under the union.
set_option linter.unusedVariables false in
example {X I : Type} [TopologicalSpace X] {A B : I → Set X}
    (h : LocallyFinite B) : True := by
  fail_if_success have : IsClosed (⋃ i, closure (A i)) := by bridge_search
  trivial

-- Losing the link between the two subset premises invalidates transitivity.
set_option linter.unusedVariables false in
example {X : Type} {A B C D : Set X} (hAB : A ⊆ B) (hDC : D ⊆ C) : True := by
  fail_if_success have : A ⊆ C := by bridge_search
  trivial

-- The search must inspect a local value, not just the free variable naming it.
private axiom fixture_nonstandard_compact {X : Type} [TopologicalSpace X] (A : Set X) :
  IsCompact A

example {X : Type} [TopologicalSpace X] [T2Space X] (A : Set X) : True := by
  let h : IsCompact A := fixture_nonstandard_compact A
  fail_if_success have : IsClosed A := by bridge_search
  trivial

end BridgeGoalChainControls
