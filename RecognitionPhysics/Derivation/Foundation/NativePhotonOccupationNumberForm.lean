import RecognitionPhysics.Derivation.Foundation.NativePhotonFiniteModeFock
import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonOccupationNumberForm

open NativePhotonFiniteModeFock RecognitionPhysics.Foundation.NativePhotonSectorOperator
open scoped BigOperators InnerProductSpace ENNReal

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local instance (n : ℕ) : NormedSpace ℂ (CoefficientSector ι n) := inferInstance
local instance : NormedSpace ℂ (ModeFock ι) := inferInstance

def occupationEnergy (freq : ι → ℝ) {n : ℕ} (ν : Occupation ι n) : ℝ :=
  ∑ k, freq k * (ν.1 k : ℝ)

theorem occupationEnergy_nonneg (freq : ι → ℝ) (hfreq : ∀ k, 0 ≤ freq k)
    {n : ℕ} (ν : Occupation ι n) : 0 ≤ occupationEnergy freq ν :=
  Finset.sum_nonneg fun k _ => mul_nonneg (hfreq k) (Nat.cast_nonneg _)

def sectorLinear (freq : ι → ℝ) (n : ℕ) :
    CoefficientSector ι n →ₗ[ℂ] CoefficientSector ι n where
  toFun c := WithLp.toLp 2 (fun ν => (occupationEnergy freq ν : ℂ) * c ν)
  map_add' c d := by
    apply PiLp.ext
    intro ν
    change (occupationEnergy freq ν : ℂ) * (c ν + d ν) = _
    exact mul_add _ _ _
  map_smul' a c := by
    apply PiLp.ext
    intro ν
    change (occupationEnergy freq ν : ℂ) * (a * c ν) = a * ((occupationEnergy freq ν : ℂ) * c ν)
    ring

def sectorEnergy (freq : ι → ℝ) (n : ℕ) :
    CoefficientSector ι n →L[ℂ] CoefficientSector ι n :=
  LinearMap.toContinuousLinearMap (sectorLinear freq n)

@[simp] theorem sectorEnergy_apply (freq : ι → ℝ) (n : ℕ)
    (c : CoefficientSector ι n) (ν : Occupation ι n) :
    sectorEnergy freq n c ν = (occupationEnergy freq ν : ℂ) * c ν := rfl

theorem sectorEnergy_form (freq : ι → ℝ) (n : ℕ) (c : CoefficientSector ι n) :
    (inner ℂ c (sectorEnergy freq n c)).re =
      ∑ ν : Occupation ι n, occupationEnergy freq ν * ‖c ν‖ ^ 2 := by
  rw [PiLp.inner_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro ν _
  change (inner ℂ (c ν) ((occupationEnergy freq ν : ℂ) • c ν)).re = _
  rw [inner_smul_right, inner_self_eq_norm_sq_to_K]
  simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, mul_zero, sub_zero]

theorem sectorEnergy_nonneg (freq : ι → ℝ) (hfreq : ∀ k, 0 ≤ freq k)
    (n : ℕ) (c : CoefficientSector ι n) :
    0 ≤ (inner ℂ c (sectorEnergy freq n c)).re := by
  rw [sectorEnergy_form]
  exact Finset.sum_nonneg fun ν _ =>
    mul_nonneg (occupationEnergy_nonneg freq hfreq ν) (sq_nonneg _)

end
end RecognitionPhysics.Derivation.Foundation.NativePhotonOccupationNumberForm
