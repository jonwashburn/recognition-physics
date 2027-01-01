import RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus.IntegerRational
import RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus.IntegerOrder
import RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus.Grow.RatioOrbitLeReflTotal
import RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus.Orbit
import RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus.Grow.SignedOrbitOrderChoiceFree

namespace RecognitionPhysics.Derivation.PRCGrow.SignedOrbitLeCongrLeftOfBalancedChoiceFree

open RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus
open RecognitionPhysics.Derivation.PRCGrow.SignedOrbitOrderChoiceFree

theorem le_congr_left_of_balanced_cf {a a' b : SignedOrbit}
    (h : SignedOrbit.balanced a a') :
    SignedOrbit.le a b ↔ SignedOrbit.le a' b := by
  rw [SignedOrbit.balanced_iff_toNat_eq] at h
  constructor
  · intro hle
    rw [le_iff_toNat_cf] at hle ⊢
    omega
  · intro hle
    rw [le_iff_toNat_cf] at hle ⊢
    omega

end RecognitionPhysics.Derivation.PRCGrow.SignedOrbitLeCongrLeftOfBalancedChoiceFree
