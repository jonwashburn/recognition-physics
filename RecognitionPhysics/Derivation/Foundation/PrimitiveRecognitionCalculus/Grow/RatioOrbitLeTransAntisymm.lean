import RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus.IntegerRational
import RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus.IntegerOrder
import RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus.Grow.RatioOrbitLeReflTotal

namespace RecognitionPhysics.Derivation.PRCGrow.RatioOrbitLeTransAntisymm

open RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus
open RecognitionPhysics.Derivation.PRCGrow.RatioOrbitLeReflTotal

theorem leQ_trans (p q r : RatioOrbit) (hpq : leQ p q) (hqr : leQ q r) : leQ p r := by
  unfold leQ at hpq hqr ⊢
  rw [SignedOrbit.le_iff_toInt_le] at hpq hqr ⊢
  simp only [SignedOrbit.mul_toInt, SignedOrbit.ofOrbit_toInt] at hpq hqr ⊢

  have hq : (0 : ℤ) < (q.den.toNat : ℤ) := by
    have := q.den_toNat_ne_zero
    omega
  have hp : (0 : ℤ) ≤ (p.den.toNat : ℤ) := Int.natCast_nonneg _
  have hr : (0 : ℤ) ≤ (r.den.toNat : ℤ) := Int.natCast_nonneg _
  have hchain : p.num.toInt * (r.den.toNat : ℤ) * (q.den.toNat : ℤ)
      ≤ r.num.toInt * (p.den.toNat : ℤ) * (q.den.toNat : ℤ) := by
    calc p.num.toInt * (r.den.toNat : ℤ) * (q.den.toNat : ℤ)
        = p.num.toInt * (q.den.toNat : ℤ) * (r.den.toNat : ℤ) := by ring
      _ ≤ q.num.toInt * (p.den.toNat : ℤ) * (r.den.toNat : ℤ) :=
          Int.mul_le_mul_of_nonneg_right hpq hr
      _ = q.num.toInt * (r.den.toNat : ℤ) * (p.den.toNat : ℤ) := by ring
      _ ≤ r.num.toInt * (q.den.toNat : ℤ) * (p.den.toNat : ℤ) :=
          Int.mul_le_mul_of_nonneg_right hqr hp
      _ = r.num.toInt * (p.den.toNat : ℤ) * (q.den.toNat : ℤ) := by ring
  exact Int.le_of_mul_le_mul_right hchain hq

theorem leQ_antisymm (p q : RatioOrbit) (hpq : leQ p q) (hqp : leQ q p) :
    RatioOrbit.crossEq p q := by
  unfold leQ at hpq hqp
  rw [SignedOrbit.le_iff_toInt_le] at hpq hqp
  simp only [SignedOrbit.mul_toInt, SignedOrbit.ofOrbit_toInt] at hpq hqp
  rw [RatioOrbit.crossEq_iff_toIntCross]
  exact Int.le_antisymm hpq hqp

end RecognitionPhysics.Derivation.PRCGrow.RatioOrbitLeTransAntisymm
