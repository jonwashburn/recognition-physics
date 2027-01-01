import RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus.IntegerRational
import RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus.IntegerOrder
import RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus.Grow.RatioOrbitLeReflTotal
import RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus.Orbit
import RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus.Grow.SignedOrbitOrderChoiceFree

namespace RecognitionPhysics.Derivation.PRCGrow.SignedOrbitLeCongrRightOfBalancedChoiceFree

open RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus
open RecognitionPhysics.Derivation.PRCGrow.SignedOrbitOrderChoiceFree

theorem le_congr_right_of_balanced_cf {a b b' : SignedOrbit}
    (h : b.balanced b') :
    a.le b ↔ a.le b' := by
  rw [SignedOrbit.balanced_iff_toNat_eq] at h
  constructor
  · intro hle
    rw [le_iff_toNat_cf] at hle ⊢
    omega
  · intro hle
    rw [le_iff_toNat_cf] at hle ⊢
    omega

end RecognitionPhysics.Derivation.PRCGrow.SignedOrbitLeCongrRightOfBalancedChoiceFree
