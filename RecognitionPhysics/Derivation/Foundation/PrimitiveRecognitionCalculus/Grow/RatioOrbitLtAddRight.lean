import RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus.IntegerRational
import RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus.IntegerOrder
import RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus.Grow.RatioOrbitLeReflTotal
import RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus.Grow.RatioOrbitLtTrichotomy
import RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus.Grow.RatioOrbitOrderAddMono

namespace RecognitionPhysics.Derivation.PRCGrow.RatioOrbitLtAddRight

open RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus
open RecognitionPhysics.Derivation.PRCGrow.RatioOrbitLeReflTotal
open RecognitionPhysics.Derivation.PRCGrow.RatioOrbitLtTrichotomy
open RecognitionPhysics.Derivation.PRCGrow.RatioOrbitOrderAddMono

theorem crossEq_add_right_cancel (p q r : RatioOrbit)
    (h : RatioOrbit.crossEq (RatioOrbit.add p r) (RatioOrbit.add q r)) :
    RatioOrbit.crossEq p q := by
  unfold RatioOrbit.crossEq at h ⊢
  simp only [RatioOrbit.add] at h
  rw [SignedOrbit.balanced_iff_toNat_eq] at h ⊢
  simp only [SignedOrbit.scaleByNat_pos, SignedOrbit.scaleByNat_neg,
             SignedOrbit.add_pos, SignedOrbit.add_neg,
             DistinctionNat.toNat_add, DistinctionNat.toNat_mul] at h ⊢
  have hdr : 0 < r.den.toNat := Nat.pos_of_ne_zero (RatioOrbit.den_toNat_ne_zero r)
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hdr hdr)
  ring_nf at h ⊢
  omega

theorem ltQ_add_right (p q r : RatioOrbit) (h : ltQ p q) :
    ltQ (RatioOrbit.add p r) (RatioOrbit.add q r) :=
  ⟨leQ_add_right p q r h.1, fun hce => h.2 (crossEq_add_right_cancel p q r hce)⟩

end RecognitionPhysics.Derivation.PRCGrow.RatioOrbitLtAddRight
