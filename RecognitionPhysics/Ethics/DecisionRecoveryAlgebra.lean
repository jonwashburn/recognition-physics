import Mathlib

namespace RecognitionPhysics.Ethics.DecisionRecoveryAlgebra

open scoped BigOperators

noncomputable section

variable {I O A : Type*} [Fintype O]

def columnInner (K L : Matrix O I ℂ) (j k : I) : ℂ :=
  ∑ r, star (K r j) * L r k

def sumDifferenceInner (K L : Matrix O I ℂ) (j k : I) : ℂ :=
  ∑ r, star (K r j + K r k) * (L r j - L r k)

theorem sumDifference_expansion (K L : Matrix O I ℂ) (j k : I) :
    sumDifferenceInner K L j k =
      columnInner K L j j - columnInner K L j k +
        columnInner K L k j - columnInner K L k k := by
  simp only [sumDifferenceInner, columnInner, star_add, add_mul, mul_sub,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

theorem columnInner_eq_gram (K L : Matrix O I ℂ) (j k : I) :
    columnInner K L j k = (K.conjTranspose * L) j k := by
  rfl

theorem diagonal_equal_of_binary_decisions (K : A → Matrix O I ℂ)
    (basis : ∀ a b j k, j ≠ k → columnInner (K a) (K b) j k = 0)
    (superposition : ∀ a b j k, j ≠ k →
      sumDifferenceInner (K a) (K b) j k = 0)
    (a b : A) (j k : I) :
    columnInner (K a) (K b) j j = columnInner (K a) (K b) k k := by
  by_cases h : j = k
  · subst k
    rfl
  · have hs := superposition a b j k h
    rw [sumDifference_expansion, basis a b j k h,
      basis a b k j (Ne.symm h), sub_zero, add_zero] at hs
    exact sub_eq_zero.mp hs

theorem kraus_gram_scalar_of_binary_decisions [Fintype I] [DecidableEq I]
    (K : A → Matrix O I ℂ) (base : I)
    (basis : ∀ a b j k, j ≠ k → columnInner (K a) (K b) j k = 0)
    (superposition : ∀ a b j k, j ≠ k →
      sumDifferenceInner (K a) (K b) j k = 0) (a b : A) :
    (K a).conjTranspose * K b =
      columnInner (K a) (K b) base base • (1 : Matrix I I ℂ) := by
  ext j k
  rw [← columnInner_eq_gram]
  by_cases h : j = k
  · subst k
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    exact diagonal_equal_of_binary_decisions K basis superposition a b j base
  · simp [basis a b j k h, Matrix.smul_apply, Matrix.one_apply, h]

theorem affine_consequence_injective {a c p q : ℝ} (hc : c ≠ 0)
    (h : a + c * p = a + c * q) : p = q := by
  exact mul_left_cancel₀ hc (add_left_cancel h)

theorem negative_consequence_order {a c p q : ℝ} (hc : c < 0) :
    a + c * p ≤ a + c * q ↔ q ≤ p := by
  simpa only [add_le_add_iff_left] using (mul_le_mul_left_of_neg hc : c * p ≤ c * q ↔ q ≤ p)

end
end RecognitionPhysics.Ethics.DecisionRecoveryAlgebra
