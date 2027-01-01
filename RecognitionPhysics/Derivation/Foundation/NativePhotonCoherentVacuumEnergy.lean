import RecognitionPhysics.Derivation.Foundation.NativePhotonCoherentEnergyKernel
import RecognitionPhysics.Derivation.Foundation.NativePhotonRawWeylCovariance
import RecognitionPhysics.Derivation.Foundation.NativePhotonRawVacuumExpectation
import RecognitionPhysics.Derivation.Foundation.NativePhotonCoherentExpectation

noncomputable section
namespace RecognitionPhysics.Derivation.Foundation.NativePhotonAtomicPostedSourceEnergy

open NativePhotonPhysicalField NativePhotonPhysicalVacuum
open NativePhotonWeightedInsertion NativePhotonRawWeylCovariance
open NativePhotonCoherentEnergyKernel NativePhotonRawVacuumExpectation
open NativePhotonCoherentExpectation
open RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativePhotonExponentialTotality
open scoped InnerProductSpace

local instance (n : ℕ) : NormedSpace ℂ (Sector n) := inferInstance
local instance : NormedSpace ℂ Carrier := inferInstance
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

theorem domainWeyl_vacuum_free_energy {CE : ℝ} (hCE : 0 ≤ CE)
    (z : Sector 1) :
    (inner ℂ
      ((domainWeyl hCE z (domainVacuum hCE) : (freeEnergy hCE).domain) : Carrier)
      (freeEnergy hCE (domainWeyl hCE z (domainVacuum hCE)))).re =
      ‖sqrtOnePhoton hCE z‖ ^ 2 := by
  have hone : inner ℂ vacuum vacuum = (1 : ℂ) :=
    inner_self_eq_one_of_norm_eq_one (𝕜 := ℂ) vacuum_norm
  have h := fullWeyl_exponentialVector_freeEnergy_inner hCE z 0 0
  simp only [exponentialVector_zero_eq_vacuum, zero_add, hone, mul_one] at h
  have he := h.trans (inner_energy_self hCE z)
  exact congrArg Complex.re he

end RecognitionPhysics.Derivation.Foundation.NativePhotonAtomicPostedSourceEnergy
