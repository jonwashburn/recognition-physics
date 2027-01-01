import RecognitionPhysics.Derivation.Foundation.NativePhotonWeylScalarDerivative
import Mathlib.Analysis.InnerProductSpace.Adjoint

noncomputable section
namespace RecognitionPhysics.Derivation.Foundation.NativePhotonWeylOperator

open NativePhotonPhysicalField NativePhotonWeylScalarDerivative
open RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativePhotonFiniteWeyl
open RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativePhotonExponentialTotality
open scoped InnerProductSpace
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000

local instance (n : ℕ) : NormedSpace ℂ (Sector n) := inferInstance
local instance : NormedSpace ℂ Carrier := inferInstance

def operator (z : Sector 1) : Carrier →L[ℂ] Carrier :=
  (fullWeyl z).toContinuousLinearEquiv.toContinuousLinearMap

@[simp] theorem operator_apply (z : Sector 1) (ψ : Carrier) :
    operator z ψ = fullWeyl z ψ := rfl

theorem operator_star (z : Sector 1) : star (operator z) = operator (-z) := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_left]
  exact (inner_weyl_translate z x y).symm

theorem operator_star_mul (z : Sector 1) : star (operator z) * operator z = 1 := by
  rw [operator_star]
  apply ContinuousLinearMap.ext
  intro x
  change fullWeyl (-z) (fullWeyl z x) = x
  rw [← fullWeyl_symm_apply]
  exact (fullWeyl z).symm_apply_apply x

theorem operator_mul_star (z : Sector 1) : operator z * star (operator z) = 1 := by
  rw [operator_star]
  apply ContinuousLinearMap.ext
  intro x
  change fullWeyl z (fullWeyl (-z) x) = x
  rw [← fullWeyl_symm_apply]
  exact (fullWeyl z).apply_symm_apply x

theorem operator_zero : operator 0 = 1 := by
  apply ContinuousLinearMap.ext
  intro x
  exact fullWeyl_zero x

theorem operator_comp (z w : Sector 1) :
    operator z * operator w = cocycle z w • operator (z + w) := by
  apply ContinuousLinearMap.ext
  intro x
  exact fullWeyl_comp z w x

theorem operator_commute_of_real_pairing (z w : Sector 1)
    (hzw : (inner ℂ z w).im = 0) : Commute (operator z) (operator w) := by
  have hwz : (inner ℂ w z).im = 0 := by
    rw [← inner_conj_symm w z]
    simp only [Complex.conj_im, hzw, neg_zero]
  change operator z * operator w = operator w * operator z
  rw [operator_comp, operator_comp]
  simp only [cocycle, hzw, hwz, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    one_smul, add_comm]

end RecognitionPhysics.Derivation.Foundation.NativePhotonWeylOperator
end
