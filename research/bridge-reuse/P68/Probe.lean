open Set
theorem twice {X P : Type*} [TopologicalSpace X] [TopologicalSpace P]
    {F : P × X → X} {a : X} (hF : Continuous F)
    (hpair : Continuous (fun p : P => (p,F (p,a)))) :
    Continuous (F ∘ (fun p : P => (p,F (p,a)))) := by
  show_term bridge_discover
