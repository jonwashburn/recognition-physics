import RecognitionPhysics.Derivation.Foundation.NativeRecordedChargeSource

namespace RecognitionPhysics.Derivation.Foundation.NativeRecordedClockGram

open Matrix Kronecker NativeSecondInsertionGram NativeRecordedChargeSource
open scoped BigOperators

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem clockBlock_columns (a b : Fin 2) :
    (∑ c : Fin 2, (clockBlock c a).transpose * clockBlock c b) =
      if a = b then (1 : M4) else 0 := by
  fin_cases a <;> fin_cases b <;> decide +kernel

theorem clockTensor_columns (x z : Occupation) :
    (∑ y : Occupation,
      (clockBlock y.1 x.1 ⊗ₖ clockBlock y.2 x.2).transpose *
        (clockBlock y.1 z.1 ⊗ₖ clockBlock y.2 z.2)) =
      if x = z then (1 : M16) else 0 := by
  simp_rw [← Matrix.kroneckerMap_transpose, ← Matrix.mul_kronecker_mul]
  rw [Fintype.sum_prod_type]
  have factor :
      (∑ a : Fin 2, ∑ b : Fin 2,
        ((clockBlock a x.1).transpose * clockBlock a z.1) ⊗ₖ
          ((clockBlock b x.2).transpose * clockBlock b z.2)) =
      (∑ a : Fin 2, (clockBlock a x.1).transpose * clockBlock a z.1) ⊗ₖ
        (∑ b : Fin 2, (clockBlock b x.2).transpose * clockBlock b z.2) := by
    ext ⟨i, j⟩ ⟨k, l⟩
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [factor, clockBlock_columns, clockBlock_columns]
  by_cases h₁ : x.1 = z.1 <;> by_cases h₂ : x.2 = z.2 <;>
    simp [h₁, h₂, Prod.ext_iff]

theorem clockTensor_right_gram (x z : Occupation) (P Q : M16) :
    (∑ y : Occupation,
      ((clockBlock y.1 x.1 ⊗ₖ clockBlock y.2 x.2) * P).transpose *
        ((clockBlock y.1 z.1 ⊗ₖ clockBlock y.2 z.2) * Q)) =
      P.transpose * (if x = z then (1 : M16) else 0) * Q := by
  calc
    _ = P.transpose *
        (∑ y : Occupation,
          (clockBlock y.1 x.1 ⊗ₖ clockBlock y.2 x.2).transpose *
            (clockBlock y.1 z.1 ⊗ₖ clockBlock y.2 z.2)) * Q := by
      simp only [Matrix.transpose_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    _ = _ := by rw [clockTensor_columns]

end RecognitionPhysics.Derivation.Foundation.NativeRecordedClockGram
