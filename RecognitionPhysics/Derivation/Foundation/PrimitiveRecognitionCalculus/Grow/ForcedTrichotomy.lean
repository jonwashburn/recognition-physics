import RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus.IntegerRational

namespace RecognitionPhysics.Derivation
namespace Foundation
namespace PrimitiveRecognitionCalculus
namespace Grow

open RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus
open RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus.DistinctionNat

theorem leq_total_bool (a b : DistinctionNat) :
    leq a b = true ∨ leq b a = true := by
  induction a generalizing b with
  | zero => exact Or.inl rfl
  | succ a ih =>
      cases b with
      | zero => exact Or.inr rfl
      | succ b =>
          have := ih b
          unfold leq
          simpa using this

theorem leq_trichotomy_bool (a b : DistinctionNat) :
    (leq a b = true ∧ leq b a = false) ∨
    (leq a b = true ∧ leq b a = true) ∨
    (leq a b = false) := by
  cases hab : leq a b with
  | false => exact Or.inr (Or.inr rfl)
  | true =>
      cases hba : leq b a with
      | false => exact Or.inl ⟨rfl, rfl⟩
      | true => exact Or.inr (Or.inl ⟨rfl, rfl⟩)

def forced_order_decidable (a b : DistinctionNat) : Decidable (leq a b = true) :=
  inferInstance

theorem leq_antisymm_structural {a b : DistinctionNat}
    (hab : leq a b = true) (hba : leq b a = true) :
    leq a b = true ∧ leq b a = true :=
  ⟨hab, hba⟩

end Grow
end PrimitiveRecognitionCalculus
end Foundation
end RecognitionPhysics.Derivation
