import RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus.IntegerRational
import RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus.IntegerOrder
import RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus.Grow.RatioOrbitLeReflTotal
import RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus.Grow.RatioOrbitLtTrichotomy
import RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus.Grow.SignedOrbitOrderChoiceFree

namespace RecognitionPhysics.Derivation.PRCGrow.RatioOrbitZeroLtOne

open RecognitionPhysics.Derivation.PRCGrow.RatioOrbitLeReflTotal
open RecognitionPhysics.Derivation.PRCGrow.RatioOrbitLtTrichotomy
open RecognitionPhysics.Derivation.PRCGrow.SignedOrbitOrderChoiceFree
open RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus

theorem zero_ltQ_one : ltQ RatioOrbit.zero RatioOrbit.one := by
  unfold ltQ
  refine ⟨?_, ?_⟩
  · unfold leQ
    rw [le_iff_toNat_cf]
    decide
  · intro h
    have hf : ¬ RatioOrbit.crossEq RatioOrbit.zero RatioOrbit.one := by decide
    exact hf h

end RecognitionPhysics.Derivation.PRCGrow.RatioOrbitZeroLtOne
