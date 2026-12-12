namespace BridgeIncidence

def Hits {R P : Type} (rows : R → Prop) (allowed : R → P → Prop)
    (chosen : P → Prop) : Prop :=
  ∀ r, rows r → ∃ p, chosen p ∧ allowed r p

theorem hits_proxy {R P : Type} {rows : R → Prop}
    {actual proxy : R → P → Prop} {chosen : P → Prop}
    (subset : ∀ r p, actual r p → proxy r p)
    (h : Hits rows actual chosen) : Hits rows proxy chosen := by
  intro r hr
  obtain ⟨p, hp, hap⟩ := h r hr
  exact ⟨p, hp, subset r p hap⟩

theorem hits_split {R P : Type} {rows : R → Prop}
    {allowed : R → P → Prop} {chosen : P → Prop}
    {r₀ : R} (hr₀ : rows r₀) :
    Hits rows allowed chosen ↔
      ∃ p, chosen p ∧ allowed r₀ p ∧
        Hits (fun r => rows r ∧ ¬ allowed r p) allowed chosen := by
  constructor
  · intro h
    obtain ⟨p, hp, h₀⟩ := h r₀ hr₀
    exact ⟨p, hp, h₀, fun r hr => h r hr.1⟩
  · rintro ⟨p, hp, _, rest⟩ r hr
    classical
    by_cases hit : allowed r p
    · exact ⟨p, hp, hit⟩
    · exact rest r ⟨hr, hit⟩

theorem pointwise_not_joint :
    (∀ i : Bool, ∃ p : Bool, p = i) ∧
      ¬ (∃ p : Bool, ∀ i : Bool, p = i) := by
  refine ⟨fun i => ⟨i, rfl⟩, ?_⟩
  rintro ⟨p, h⟩
  have contradiction : false = true := (h false).symm.trans (h true)
  cases contradiction

#print axioms hits_proxy
#print axioms hits_split
#print axioms pointwise_not_joint

end BridgeIncidence
