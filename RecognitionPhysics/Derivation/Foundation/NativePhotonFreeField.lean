import RecognitionPhysics.Derivation.Foundation.NativePhotonMomentumMeasure
import RecognitionPhysics.Derivation.Foundation.NativePhotonMultiplier
import RecognitionPhysics.Foundation.NativePhotonSectorOperator
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonFreeField

open MeasureTheory
open NativePhotonDispersion NativePhotonMomentumMeasure NativePhotonMultiplier
open scoped ENNReal

noncomputable section

abbrev Polarization (n : ℕ) := EuclideanSpace ℂ (Fin n → Fin 3)

abbrev RawSector (n : ℕ) : Type := Lp (Polarization n) 2 (sectorMeasure n)

abbrev RawCarrier : Type := lp RawSector 2

def sectorOperator {CE : ℝ} (hCE : 0 ≤ CE) (n : ℕ) :
    RawSector n →L[ℂ] RawSector n :=
  multiplier (sectorWeight hCE n (sectorMeasure n))

theorem sectorOperator_ae {CE : ℝ} (hCE : 0 ≤ CE) (n : ℕ) (f : RawSector n) :
    sectorOperator hCE n f =ᵐ[sectorMeasure n]
      fun k => (sectorEnergy CE n k : ℂ) • f k := by
  filter_upwards [multiplier_ae (sectorWeight hCE n (sectorMeasure n)) f,
    sectorWeight_ae hCE n (sectorMeasure n)] with k hk hw
  simpa only [sectorOperator, hw] using hk

theorem sectorOperator_isSelfAdjoint {CE : ℝ} (hCE : 0 ≤ CE) (n : ℕ) :
    IsSelfAdjoint (sectorOperator hCE n) :=
  multiplier_isSelfAdjoint _

theorem sectorOperator_nonneg {CE : ℝ} (hCE : 0 ≤ CE) (n : ℕ) (f : RawSector n) :
    0 ≤ (inner ℂ f (sectorOperator hCE n f)).re :=
  multiplier_nonneg _ (sectorWeight_nonneg hCE n (sectorMeasure n)) f

theorem sectorOperator_succ_injective {CE : ℝ} (hCE : 0 < CE) (n : ℕ) :
    Function.Injective (sectorOperator hCE.le (n + 1)) := by
  intro f g hfg
  apply Lp.ext
  filter_upwards [sectorOperator_ae hCE.le (n + 1) f,
    sectorOperator_ae hCE.le (n + 1) g, sectorEnergy_succ_ae_pos hCE n]
    with k hf hg hp
  have he := congrArg (fun F : RawSector (n + 1) => F k) hfg
  dsimp only at he
  rw [hf, hg] at he
  have hne : (sectorEnergy CE (n + 1) k : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt hp)
  have hi := congrArg
    (fun v : Polarization (n + 1) => (sectorEnergy CE (n + 1) k : ℂ)⁻¹ • v) he
  simpa only [smul_smul, inv_mul_cancel₀ hne, one_smul] using hi

def freeOperator {CE : ℝ} (hCE : 0 ≤ CE) : RawCarrier →ₗ.[ℂ] RawCarrier :=
  RecognitionPhysics.Foundation.NativePhotonSectorOperator.operator (sectorOperator hCE)

theorem freeOperator_domain {CE : ℝ} (hCE : 0 ≤ CE) (ψ : RawCarrier) :
    ψ ∈ (freeOperator hCE).domain ↔
      Memℓp (fun n => sectorOperator hCE n (ψ n)) 2 := Iff.rfl

theorem freeOperator_isSelfAdjoint {CE : ℝ} (hCE : 0 ≤ CE) :
    IsSelfAdjoint (freeOperator hCE) :=
  RecognitionPhysics.Foundation.NativePhotonSectorOperator.operator_isSelfAdjoint _
    (sectorOperator_isSelfAdjoint hCE)

theorem freeOperator_isClosed {CE : ℝ} (hCE : 0 ≤ CE) :
    (freeOperator hCE).IsClosed :=
  RecognitionPhysics.Foundation.NativePhotonSectorOperator.operator_isClosed _ (sectorOperator_isSelfAdjoint hCE)

theorem freeOperator_nonneg {CE : ℝ} (hCE : 0 ≤ CE)
    (ψ : (freeOperator hCE).domain) :
    0 ≤ (inner ℂ (ψ : RawCarrier) (freeOperator hCE ψ)).re :=
  RecognitionPhysics.Foundation.NativePhotonSectorOperator.operator_nonneg _ (sectorOperator_nonneg hCE) ψ

theorem freeOperator_kernel_succ {CE : ℝ} (hCE : 0 < CE)
    (ψ : (freeOperator hCE.le).domain) (hψ : freeOperator hCE.le ψ = 0) (n : ℕ) :
    (ψ : RawCarrier) (n + 1) = 0 := by
  apply sectorOperator_succ_injective hCE n
  have he := congrArg (fun f : RawCarrier => f (n + 1)) hψ
  simpa only [freeOperator, RecognitionPhysics.Foundation.NativePhotonSectorOperator.operator_apply,
    lp.coeFn_zero, Pi.zero_apply, map_zero] using he

end
end RecognitionPhysics.Derivation.Foundation.NativePhotonFreeField
