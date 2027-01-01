import RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus.IntegerRational
import RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus.IntegerOrder
import RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus.Grow.RatioOrbitLeReflTotal
import RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus.Grow.RatioOrbitLtTrichotomy

namespace RecognitionPhysics.Derivation.PRCGrow.RatioOrbitRecipPos

open RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus
open RecognitionPhysics.Derivation.PRCGrow.RatioOrbitLeReflTotal
open RecognitionPhysics.Derivation.PRCGrow.RatioOrbitLtTrichotomy

theorem ltQ_recipNonzero_pos (p : RatioOrbit)
    (h : ¬ SignedOrbit.balanced p.num SignedOrbit.zero)
    (hlt : ltQ RatioOrbit.zero p) :
    ltQ RatioOrbit.zero (RatioOrbit.recipNonzero p h) := by

  unfold ltQ at hlt
  obtain ⟨hle, hne⟩ := hlt

  have h0num : (RatioOrbit.zero).num.toInt = 0 := by
    show SignedOrbit.zero.toInt = 0
    exact SignedOrbit.zero_toInt
  have h0den : (RatioOrbit.zero).den.toNat = 1 := by decide

  unfold leQ at hle
  rw [SignedOrbit.le_iff_toInt_le] at hle
  first
  | rw [SignedOrbit.scaleByNat_toInt, SignedOrbit.scaleByNat_toInt] at hle
  | rw [SignedOrbit.mul_toInt, SignedOrbit.mul_toInt,
        SignedOrbit.ofOrbit_toInt, SignedOrbit.ofOrbit_toInt] at hle
  rw [h0num, h0den] at hle

  rw [RatioOrbit.crossEq_iff_toIntCross] at hne
  rw [h0num, h0den] at hne

  have hpos : 0 < p.num.toInt := by omega

  have hflag : p.num.nonnegFlag = true :=
    (SignedOrbit.nonnegFlag_eq_true_iff p.num).mpr (by omega)

  have hrecip_toInt : (RatioOrbit.recipNonzero p h).num.toInt = (p.den.toNat : ℤ) := by
    unfold RatioOrbit.recipNonzero
    first
    | rw [if_pos hflag, SignedOrbit.ofOrbit_toInt]
    | (simp only [if_pos hflag]; rw [SignedOrbit.ofOrbit_toInt])
  have hden_pos : (p.den.toNat : ℤ) > 0 := by
    have := RatioOrbit.den_toNat_ne_zero p
    omega

  unfold ltQ
  refine ⟨?_, ?_⟩

  · unfold leQ
    rw [SignedOrbit.le_iff_toInt_le]
    first
    | rw [SignedOrbit.scaleByNat_toInt, SignedOrbit.scaleByNat_toInt]
    | rw [SignedOrbit.mul_toInt, SignedOrbit.mul_toInt,
          SignedOrbit.ofOrbit_toInt, SignedOrbit.ofOrbit_toInt]
    rw [h0num, h0den, hrecip_toInt]
    omega

  · rw [RatioOrbit.crossEq_iff_toIntCross]
    rw [h0num, h0den, hrecip_toInt]
    omega

end RecognitionPhysics.Derivation.PRCGrow.RatioOrbitRecipPos
