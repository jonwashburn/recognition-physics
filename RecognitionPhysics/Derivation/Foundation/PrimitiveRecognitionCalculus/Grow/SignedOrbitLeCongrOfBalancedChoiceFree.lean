import RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus.IntegerRational
import RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus.IntegerOrder
import RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus.Grow.RatioOrbitLeReflTotal
import RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus.Orbit
import RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus.Grow.SignedOrbitLeCongrRightOfBalancedChoiceFree
import RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus.Grow.SignedOrbitLeCongrLeftOfBalancedChoiceFree

namespace RecognitionPhysics.Derivation.PRCGrow.SignedOrbitLeCongrOfBalancedChoiceFree

open RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus
open RecognitionPhysics.Derivation.PRCGrow.SignedOrbitLeCongrRightOfBalancedChoiceFree
open RecognitionPhysics.Derivation.PRCGrow.SignedOrbitLeCongrLeftOfBalancedChoiceFree

theorem le_congr_of_balanced_cf {a a' b b' : SignedOrbit}
    (ha : SignedOrbit.balanced a a') (hb : SignedOrbit.balanced b b') :
    SignedOrbit.le a b ↔ SignedOrbit.le a' b' :=
  (le_congr_left_of_balanced_cf ha).trans (le_congr_right_of_balanced_cf hb)

end RecognitionPhysics.Derivation.PRCGrow.SignedOrbitLeCongrOfBalancedChoiceFree
