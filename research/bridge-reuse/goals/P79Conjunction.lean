theorem p79_equal_endpoints {T : Type*} [PartialOrder T] (a b c : T)
    (ab : a ≤ b) (bc : b ≤ c) (h : a = c) : b = c := by
  show_term bridge_discover
#print axioms p79_equal_endpoints
