import RecognitionPhysics.Derivation.Foundation.NativePhotonKernelGram
import Mathlib.Tactic

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonKernelAlgebra

open MeasureTheory NativePhotonMomentumMeasure NativePhotonFreeField
open NativePhotonPhysicalField NativePhotonKernelGram
open scoped BigOperators InnerProductSpace

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def kernelTensorLeft (X : H) : Sector 1 →ₗ[ℂ] Kernel H :=
  ((fiberTensorLeft X).compLpL 2 (sectorMeasure 1)).toLinearMap.comp
    (physicalSubmodule 1).subtype

@[simp] theorem kernelTensorLeft_apply (X : H) (f : Sector 1) :
    kernelTensorLeft X f = kernelTensor f X := rfl

theorem kernelTensor_add_left (f g : Sector 1) (X : H) :
    kernelTensor (f + g) X = kernelTensor f X + kernelTensor g X :=
  (kernelTensorLeft X).map_add f g

theorem kernelTensor_smul_left (c : ℂ) (f : Sector 1) (X : H) :
    kernelTensor (c • f) X = c • kernelTensor f X :=
  (kernelTensorLeft X).map_smul c f

theorem kernelTensor_add_right (f : Sector 1) (X Y : H) :
    kernelTensor f (X + Y) = kernelTensor f X + kernelTensor f Y := by
  apply Lp.ext
  filter_upwards [kernelTensor_ae f (X + Y), kernelTensor_ae f X,
    kernelTensor_ae f Y, Lp.coeFn_add (kernelTensor f X) (kernelTensor f Y)]
    with k hxy hx hy ha
  rw [hxy, ha]
  change fiberTensor ((f : RawSector 1) k) (X + Y) =
    kernelTensor f X k + kernelTensor f Y k
  rw [hx, hy]
  apply PiLp.ext
  intro p
  simp only [fiberTensor_apply, PiLp.add_apply, smul_add]

theorem kernelTensor_smul_right (c : ℂ) (f : Sector 1) (X : H) :
    kernelTensor f (c • X) = c • kernelTensor f X := by
  apply Lp.ext
  filter_upwards [kernelTensor_ae f (c • X), kernelTensor_ae f X,
    Lp.coeFn_smul c (kernelTensor f X)] with k hcx hx hs
  rw [hcx, hs]
  change fiberTensor ((f : RawSector 1) k) (c • X) = c • kernelTensor f X k
  rw [hx]
  apply PiLp.ext
  intro p
  simp only [fiberTensor_apply, PiLp.smul_apply]
  exact smul_comm _ c X

def kernelTensorRight (f : Sector 1) : H →ₗ[ℂ] Kernel H where
  toFun X := kernelTensor f X
  map_add' := kernelTensor_add_right f
  map_smul' c X := by simpa using kernelTensor_smul_right c f X

@[simp] theorem kernelTensorRight_apply (f : Sector 1) (X : H) :
    kernelTensorRight f X = kernelTensor f X := rfl

theorem kernelTensor_sum_left {ι : Type*} (s : Finset ι)
    (f : ι → Sector 1) (X : H) :
    kernelTensor (∑ i ∈ s, f i) X = ∑ i ∈ s, kernelTensor (f i) X :=
  map_sum (kernelTensorLeft X) f s

theorem kernelTensor_sum_right {ι : Type*} (s : Finset ι)
    (f : Sector 1) (X : ι → H) :
    kernelTensor f (∑ i ∈ s, X i) = ∑ i ∈ s, kernelTensor f (X i) :=
  map_sum (kernelTensorRight f) X s

theorem kernel_sum_change_coefficients {ι κ : Type*} [Fintype ι] [Fintype κ]
    (v : ι → Sector 1) (w : κ → Sector 1) (c : κ → ι → ℂ)
    (hv : ∀ j, v j = ∑ k, c k j • w k) (X : ι → H) :
    (∑ j, kernelTensor (v j) (X j)) =
      ∑ k, kernelTensor (w k) (∑ j, c k j • X j) := by
  calc
    _ = ∑ j, ∑ k, c k j • kernelTensor (w k) (X j) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [hv j, kernelTensor_sum_left]
      simp only [kernelTensor_smul_left]
    _ = ∑ k, ∑ j, c k j • kernelTensor (w k) (X j) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      rw [kernelTensor_sum_right]
      simp only [kernelTensor_smul_right]

end
end RecognitionPhysics.Derivation.Foundation.NativePhotonKernelAlgebra
