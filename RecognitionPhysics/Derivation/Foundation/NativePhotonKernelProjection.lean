import RecognitionPhysics.Derivation.Foundation.NativePhotonKernelGram
import RecognitionPhysics.Derivation.Foundation.NativePhotonJointModeBasis
import Mathlib.Tactic

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonKernelProjection

open NativePhotonPhysicalField NativePhotonKernelGram NativePhotonJointModeBasis
open scoped BigOperators InnerProductSpace

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

def outsideCoefficients (S : Finset ι) (X : ι → H) : ι → H :=
  fun i => if i ∈ S then 0 else X i

def outsideKernel (v : ι → Sector 1) (S : Finset ι) (X : ι → H) : Kernel H :=
  ∑ i, kernelTensor (v i) (outsideCoefficients S X i)

theorem outsideKernel_norm_sq (v : ι → Sector 1) (hv : Orthonormal ℂ v)
    (S : Finset ι) (X : ι → H) :
    ‖outsideKernel v S X‖ ^ 2 = ∑ i ∈ Sᶜ, ‖X i‖ ^ 2 := by
  rw [outsideKernel, kernelTensor_orthonormal_parseval v hv]
  have hset : Sᶜ = Finset.univ.filter (fun i => i ∉ S) := by
    ext i
    simp
  rw [hset, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ S <;> simp [outsideCoefficients, hi]

theorem outsideKernel_inner_full (v : ι → Sector 1) (hv : Orthonormal ℂ v)
    (S : Finset ι) (X : ι → H) :
    inner ℂ (outsideKernel v S X) (∑ i, kernelTensor (v i) (X i)) =
      inner ℂ (outsideKernel v S X) (outsideKernel v S X) := by
  simp only [outsideKernel, kernelTensor_orthonormal_sum_inner v hv]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ S <;> simp [outsideCoefficients, hi]

theorem outsideKernel_inner_coarse (v : ι → Sector 1) (S : Finset ι)
    (X : ι → H) (f : κ → Sector 1) (Y : κ → H)
    (horth : ∀ i, i ∉ S → ∀ j, inner ℂ (v i) (f j) = 0) :
    inner ℂ (outsideKernel v S X) (∑ j, kernelTensor (f j) (Y j)) = 0 := by
  rw [outsideKernel, kernelTensor_sum_inner]
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  by_cases hi : i ∈ S
  · simp [outsideCoefficients, hi]
  · rw [horth i hi j, zero_mul]

theorem outside_coefficients_le_kernel_error
    (v : ι → Sector 1) (hv : Orthonormal ℂ v) (S : Finset ι)
    (X : ι → H) (f : κ → Sector 1) (Y : κ → H)
    (horth : ∀ i, i ∉ S → ∀ j, inner ℂ (v i) (f j) = 0) :
    (∑ i ∈ Sᶜ, ‖X i‖ ^ 2) ≤
      ‖(∑ i, kernelTensor (v i) (X i)) - ∑ j, kernelTensor (f j) (Y j)‖ ^ 2 := by
  let O := outsideKernel v S X
  let R := (∑ i, kernelTensor (v i) (X i)) - ∑ j, kernelTensor (f j) (Y j)
  have hpair : inner ℂ O R = inner ℂ O O := by
    dsimp only [O, R]
    rw [inner_sub_right, outsideKernel_inner_full v hv,
      outsideKernel_inner_coarse v S X f Y horth, sub_zero]
  have hcs := re_inner_le_norm (𝕜 := ℂ) O R
  have hsq : ‖O‖ ^ 2 ≤ ‖O‖ * ‖R‖ := by
    change (inner ℂ O R).re ≤ ‖O‖ * ‖R‖ at hcs
    rw [hpair, inner_self_eq_norm_sq_to_K] at hcs
    simpa only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
      Complex.ofReal_re] using hcs
  have hnorm : ‖O‖ ≤ ‖R‖ := by
    by_cases hO : O = 0
    · simpa only [hO, norm_zero] using norm_nonneg R
    · have hpos := norm_pos_iff.mpr hO
      nlinarith
  rw [← outsideKernel_norm_sq v hv S X]
  exact pow_le_pow_left₀ (norm_nonneg O) hnorm 2

theorem jointBasis_outside_le_kernel_error
    (v : ι → Sector 1) (f : κ → Sector 1) (d : JointBasis v f)
    [DecidableEq d.indices] (X : d.indices → H) (Y : κ → H) :
    (∑ i ∈ d.selectedᶜ, ‖X i‖ ^ 2) ≤
      ‖(∑ i, kernelTensor (d.modes i) (X i)) -
        ∑ j, kernelTensor (f j) (Y j)‖ ^ 2 := by
  classical
  exact outside_coefficients_le_kernel_error d.modes d.modes_orthonormal
    d.selected X f Y (fun i hi j => d.outside_inner_fixed_eq_zero i hi j)

end
end RecognitionPhysics.Derivation.Foundation.NativePhotonKernelProjection
