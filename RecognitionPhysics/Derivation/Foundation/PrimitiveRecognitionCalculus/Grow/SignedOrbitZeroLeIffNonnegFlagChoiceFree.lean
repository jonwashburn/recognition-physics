import RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus.IntegerRational
import RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus.IntegerOrder
import RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus.Grow.RatioOrbitLeReflTotal
import RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus.Orbit
import RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus.OrbitArithmetic
import RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus.Grow.SignedOrbitOrderChoiceFree

namespace RecognitionPhysics.Derivation.PRCGrow.SignedOrbitZeroLeIffNonnegFlagChoiceFree

open RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus
open RecognitionPhysics.Derivation.PRCGrow.SignedOrbitOrderChoiceFree

theorem zero_le_iff_nonnegFlag_cf (z : SignedOrbit) :
    SignedOrbit.le SignedOrbit.zero z ↔ z.nonnegFlag = true := by
  rw [le_iff_nonnegFlag_sub_cf]
  unfold SignedOrbit.nonnegFlag
  rw [leq_eq_true_iff_cf, leq_eq_true_iff_cf]
  have hp : (SignedOrbit.sub z SignedOrbit.zero).pos = z.pos + DistinctionNat.zero := rfl
  have hn : (SignedOrbit.sub z SignedOrbit.zero).neg = z.neg + DistinctionNat.zero := rfl
  rw [hp, hn, DistinctionNat.toNat_add, DistinctionNat.toNat_add,
      DistinctionNat.toNat_zero, Nat.add_zero, Nat.add_zero]

end RecognitionPhysics.Derivation.PRCGrow.SignedOrbitZeroLeIffNonnegFlagChoiceFree
