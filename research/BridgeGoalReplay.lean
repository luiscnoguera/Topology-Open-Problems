-- This trusted benchmark file is loaded by BridgeProIntake.mjs --lean-goal.
open Set Filter Topology

namespace BridgeGoalReplay

theorem compact_image {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {s : Set X} (h₁ : IsCompact s) (h₂ : Continuous f) :
    IsCompact (f '' s) := by show_term bridge_search

theorem compact_closed {X : Type} [TopologicalSpace X] [T2Space X]
    {s : Set X} (h : IsCompact s) : IsClosed s := by show_term bridge_search

theorem connected_image {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {s : Set X} (h₁ : IsConnected s) (h₂ : Continuous f) :
    IsConnected (f '' s) := by show_term bridge_search

theorem closed_quotient {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (h₁ : Continuous f) (h₂ : IsClosedMap f) (h₃ : Function.Surjective f) :
    IsQuotientMap f := by show_term bridge_search

theorem closure_mono_test {X : Type} [TopologicalSpace X] {s t : Set X} (h : s ⊆ t) :
    closure s ⊆ closure t := by show_term bridge_search

theorem countable_union {X : Type} {s : ℕ → Set X} (h : ∀ n, (s n).Countable) :
    (⋃ n, s n).Countable := by show_term bridge_search

theorem dense_superset {X : Type} [TopologicalSpace X] {s t : Set X} (h : Dense s) (hs : s ⊆ t) :
    Dense t := by show_term bridge_search

theorem compact_prod {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {s : Set X} {t : Set Y} (hs : IsCompact s) (ht : IsCompact t) :
    IsCompact (s ×ˢ t) := by show_term bridge_search

-- Neither removing a hypothesis nor moving it onto a different function or set
-- is a valid bridge. Each test requires failure under the *same* search budget.
set_option linter.unusedVariables false in
example {X : Type} [TopologicalSpace X] {s : Set X} (h : IsCompact s) : True := by
  fail_if_success have : IsClosed s := by bridge_search
  trivial

set_option linter.unusedVariables false in
example {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {s : Set X} (hs : IsConnected s) : True := by
  fail_if_success have : IsConnected (f '' s) := by bridge_search
  trivial

set_option linter.unusedVariables false in
example {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : X → Y} {s : Set X} (hs : IsConnected s) (hg : Continuous g) : True := by
  fail_if_success have : IsConnected (f '' s) := by bridge_search
  trivial

set_option linter.unusedVariables false in
example {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {s t : Set X} (hs : IsCompact t) (hf : Continuous f) : True := by
  fail_if_success have : IsCompact (f '' s) := by bridge_search
  trivial

#print axioms compact_image
#print axioms compact_closed
#print axioms connected_image
#print axioms closed_quotient
#print axioms closure_mono_test
#print axioms countable_union
#print axioms dense_superset
#print axioms compact_prod

end BridgeGoalReplay
