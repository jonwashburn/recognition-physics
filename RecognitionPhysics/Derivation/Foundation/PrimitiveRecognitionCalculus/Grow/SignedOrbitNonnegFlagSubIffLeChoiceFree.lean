import RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus.IntegerRational
import RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus.IntegerOrder
import RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus.Grow.SignedOrbitZeroLeIffNonnegFlagChoiceFree
import RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus.Orbit

namespace RecognitionPhysics.Derivation.PRCGrow.SignedOrbitNonnegFlagSubIffLeChoiceFree

open RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus
open RecognitionPhysics.Derivation.PRCGrow.SignedOrbitZeroLeIffNonnegFlagChoiceFree
open SignedOrbit

theorem nonnegFlag_sub_iff_le_cf (a b : SignedOrbit) :
    (a.sub b).nonnegFlag = true ↔ b.le a := by
  rw [← zero_le_iff_nonnegFlag_cf]
  unfold le
  exact nonneg_iff_of_balanced (sub_zero_balanced _)

end RecognitionPhysics.Derivation.PRCGrow.SignedOrbitNonnegFlagSubIffLeChoiceFree
