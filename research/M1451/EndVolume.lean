import Mathlib
namespace EndVolume

def PersistentProfile (ι : Type*) := { f : ℕ → ι // ∀ n, f (n+1) = f n }

theorem persistentValue {ι : Type*} (e : PersistentProfile ι) (n : ℕ) :
    e.val n = e.val 0 := by
  induction n with
  | zero => rfl
  | succ n ih => exact (e.property n).trans ih

theorem initialComponentInjective {ι : Type*} :
    Function.Injective (fun e : PersistentProfile ι => e.val 0) := by
  intro a b h
  apply Subtype.ext
  funext n
  exact (persistentValue a n).trans (h.trans (persistentValue b n).symm)

theorem infiniteEndObstruction {E ι : Type*} [Infinite E] [Finite ι]
    (f : E → PersistentProfile ι) (hf : Function.Injective f) : False := by
  let g : E → ι := fun e => (f e).val 0
  have hg : Function.Injective g := initialComponentInjective.comp hf
  letI : Finite E := Finite.of_injective g hg
  exact (not_finite E) inferInstance

end EndVolume
#print axioms EndVolume.persistentValue
#print axioms EndVolume.initialComponentInjective
#print axioms EndVolume.infiniteEndObstruction
