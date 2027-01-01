import RecognitionPhysics.Derivation.Foundation.NativePhotonPhysicalField
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Tactic

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonKernelGram

open MeasureTheory NativePhotonMomentumMeasure NativePhotonFreeField
open NativePhotonPhysicalField
open scoped BigOperators InnerProductSpace ENNReal

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

abbrev PhotonPolarizationIndex := Fin 1 → Fin 3

abbrev KernelFiber (H : Type*) [NormedAddCommGroup H] :=
  PiLp 2 (fun _ : PhotonPolarizationIndex => H)

abbrev Kernel (H : Type*) [NormedAddCommGroup H] :=
  Lp (KernelFiber H) 2 (sectorMeasure 1)

def fiberTensor (u : Polarization 1) (X : H) : KernelFiber H :=
  WithLp.toLp 2 (fun p => u p • X)

@[simp] theorem fiberTensor_apply (u : Polarization 1) (X : H)
    (p : PhotonPolarizationIndex) : fiberTensor u X p = u p • X := rfl

theorem fiberTensor_norm_sq (u : Polarization 1) (X : H) :
    ‖fiberTensor u X‖ ^ 2 = ‖u‖ ^ 2 * ‖X‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  simp only [fiberTensor_apply, norm_smul, mul_pow, Finset.sum_mul]

theorem fiberTensor_norm (u : Polarization 1) (X : H) :
    ‖fiberTensor u X‖ = ‖u‖ * ‖X‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [fiberTensor_norm_sq, mul_pow]

def fiberTensorLinear (X : H) : Polarization 1 →ₗ[ℂ] KernelFiber H where
  toFun u := fiberTensor u X
  map_add' u v := by
    apply PiLp.ext
    intro p
    simp only [fiberTensor_apply, PiLp.add_apply, add_smul]
  map_smul' c u := by
    apply PiLp.ext
    intro p
    simp only [fiberTensor_apply, PiLp.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply]

def fiberTensorLeft (X : H) : Polarization 1 →L[ℂ] KernelFiber H :=
  (fiberTensorLinear X).mkContinuous ‖X‖ (by
    intro u
    change ‖fiberTensor u X‖ ≤ ‖X‖ * ‖u‖
    rw [fiberTensor_norm, mul_comm])

@[simp] theorem fiberTensorLeft_apply (X : H) (u : Polarization 1) :
    fiberTensorLeft X u = fiberTensor u X := rfl

theorem fiberTensor_inner (u v : Polarization 1) (X Y : H) :
    inner ℂ (fiberTensor u X) (fiberTensor v Y) =
      inner ℂ u v * inner ℂ X Y := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p _
  simp only [fiberTensor_apply, inner_smul_left, inner_smul_right,
    RCLike.inner_apply', mul_assoc]
  ring

def kernelTensor (f : Sector 1) (X : H) : Kernel H :=
  (fiberTensorLeft X).compLpL 2 (sectorMeasure 1) (f : RawSector 1)

theorem kernelTensor_ae (f : Sector 1) (X : H) :
    kernelTensor f X =ᵐ[sectorMeasure 1]
      fun k => fiberTensor ((f : RawSector 1) k) X :=
  (fiberTensorLeft X).coeFn_compLpL (f : RawSector 1)

theorem kernelTensor_coordinates_ae (f : Sector 1) (X : H) :
    ∀ᵐ k ∂sectorMeasure 1, ∀ p : PhotonPolarizationIndex,
      kernelTensor f X k p = (f : RawSector 1) k p • X := by
  filter_upwards [kernelTensor_ae f X] with k hk
  intro p
  rw [hk, fiberTensor_apply]

theorem kernelTensor_inner (f g : Sector 1) (X Y : H) :
    inner ℂ (kernelTensor f X) (kernelTensor g Y) =
      inner ℂ f g * inner ℂ X Y := by
  rw [L2.inner_def]
  calc
    (∫ k, inner ℂ (kernelTensor f X k) (kernelTensor g Y k) ∂sectorMeasure 1) =
        ∫ k, inner ℂ ((f : RawSector 1) k) ((g : RawSector 1) k) *
          inner ℂ X Y ∂sectorMeasure 1 := by
      apply integral_congr_ae
      filter_upwards [kernelTensor_ae f X, kernelTensor_ae g Y] with k hf hg
      rw [hf, hg, fiberTensor_inner]
    _ = (∫ k, inner ℂ ((f : RawSector 1) k) ((g : RawSector 1) k)
          ∂sectorMeasure 1) * inner ℂ X Y :=
      integral_mul_const (inner ℂ X Y) _
    _ = inner ℂ f g * inner ℂ X Y := rfl

theorem kernelTensor_norm_sq (f : Sector 1) (X : H) :
    ‖kernelTensor f X‖ ^ 2 = ‖f‖ ^ 2 * ‖X‖ ^ 2 := by
  have h := congrArg Complex.re (kernelTensor_inner f f X X)
  simpa only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re] using h

theorem kernelTensor_norm (f : Sector 1) (X : H) :
    ‖kernelTensor f X‖ = ‖f‖ * ‖X‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [kernelTensor_norm_sq, mul_pow]

theorem kernelTensor_sum_inner {ι κ : Type*} [Fintype ι] [Fintype κ]
    (v : ι → Sector 1) (w : κ → Sector 1) (X : ι → H) (Y : κ → H) :
    inner ℂ (∑ i, kernelTensor (v i) (X i)) (∑ j, kernelTensor (w j) (Y j)) =
      ∑ i, ∑ j, inner ℂ (v i) (w j) * inner ℂ (X i) (Y j) := by
  simp only [sum_inner, inner_sum, kernelTensor_inner]
  exact Finset.sum_comm

theorem kernelTensor_orthonormal_sum_inner {ι : Type*} [Fintype ι]
    (v : ι → Sector 1) (hv : Orthonormal ℂ v) (X Y : ι → H) :
    inner ℂ (∑ i, kernelTensor (v i) (X i)) (∑ i, kernelTensor (v i) (Y i)) =
      ∑ i, inner ℂ (X i) (Y i) := by
  classical
  rw [kernelTensor_sum_inner]
  simp only [orthonormal_iff_ite.mp hv, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem kernelTensor_orthonormal_parseval {ι : Type*} [Fintype ι]
    (v : ι → Sector 1) (hv : Orthonormal ℂ v) (X : ι → H) :
    ‖∑ i, kernelTensor (v i) (X i)‖ ^ 2 = ∑ i, ‖X i‖ ^ 2 := by
  calc
    ‖∑ i, kernelTensor (v i) (X i)‖ ^ 2 =
        (inner ℂ (∑ i, kernelTensor (v i) (X i))
          (∑ i, kernelTensor (v i) (X i))).re := by
      simpa only [RCLike.re_eq_complex_re] using
        (norm_sq_eq_re_inner (𝕜 := ℂ) (∑ i, kernelTensor (v i) (X i)))
    _ = (∑ i, inner ℂ (X i) (X i)).re :=
      congrArg Complex.re (kernelTensor_orthonormal_sum_inner v hv X X)
    _ = ∑ i, ‖X i‖ ^ 2 := by
      rw [Complex.re_sum]
      apply Finset.sum_congr rfl
      intro i _
      simpa only [RCLike.re_eq_complex_re] using
        (norm_sq_eq_re_inner (𝕜 := ℂ) (X i)).symm

end
end RecognitionPhysics.Derivation.Foundation.NativePhotonKernelGram
