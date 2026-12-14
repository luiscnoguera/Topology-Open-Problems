open Filter Topology

theorem phase_limit_unique {G : Type*} [TopologicalSpace G] [T2Space G]
    (d : ℕ → G) (p q : G)
    (hp : Tendsto d atTop (𝓝 p)) (hq : Tendsto d atTop (𝓝 q)) :
    p = q := by
  show_term bridge_discover

#print axioms phase_limit_unique
