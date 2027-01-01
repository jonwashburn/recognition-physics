import RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus.IntegerRational
import RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus.IntegerOrder
import RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus.Grow.RatioOrbitLeReflTotal
import RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus.Orbit

namespace RecognitionPhysics.Derivation.PRCGrow.SignedOrbitMulBalancedZeroOfBalancedZeroRightChoiceFree

open RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus

theorem mul_balanced_zero_of_balanced_zero_right_cf
    (z w : SignedOrbit)
    (hw : w.balanced SignedOrbit.zero) :
    (z.mul w).balanced SignedOrbit.zero := by
  rw [SignedOrbit.balanced_iff_toNat_eq] at hw ⊢
  simp only [SignedOrbit.mul_pos, SignedOrbit.mul_neg, SignedOrbit.zero,
    DistinctionNat.toNat_add, DistinctionNat.toNat_mul, DistinctionNat.toNat_zero,
    Nat.add_zero, Nat.zero_add] at hw ⊢
  rw [hw]

end RecognitionPhysics.Derivation.PRCGrow.SignedOrbitMulBalancedZeroOfBalancedZeroRightChoiceFree
