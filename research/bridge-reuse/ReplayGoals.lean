import Mathlib
open Set Topology

theorem replay_p74_rectangle {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (U : Set X) (hU : IsOpen U) : IsOpen (U ×ˢ (univ : Set Y)) :=
  hU.prod isOpen_univ

theorem replay_p79_equal_endpoints {T : Type*} [PartialOrder T] (a b c : T)
    (ab : a ≤ b) (bc : b ≤ c) (h : a = c) : b = c :=
  le_antisymm bc (h ▸ ab)

theorem replay_p83_compact_step {X : Type*} [TopologicalSpace X]
    (K D : Set X) (hK : IsCompact K) (hD : IsClosed D) : IsCompact (K ∩ D) :=
  IsCompact.inter_right hK hD

#print axioms replay_p74_rectangle
#print axioms replay_p79_equal_endpoints
#print axioms replay_p83_compact_step
