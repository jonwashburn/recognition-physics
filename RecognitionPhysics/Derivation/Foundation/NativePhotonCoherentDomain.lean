import RecognitionPhysics.Derivation.Foundation.NativePhotonRawWeylCovariance
import RecognitionPhysics.Derivation.Foundation.NativePhotonPhysicalVacuum

noncomputable section
namespace RecognitionPhysics.Derivation.Foundation.NativePhotonLoadedRawEnergy

open NativePhotonPhysicalField NativePhotonPhysicalVacuum
open NativePhotonRawWeylCovariance
open RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativePhotonExponentialTotality
open scoped InnerProductSpace BigOperators

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
local instance (n : ℕ) : NormedSpace ℂ (Sector n) := inferInstance
local instance : NormedSpace ℂ Carrier := inferInstance
variable {CE : ℝ} (hCE : 0 ≤ CE)

def coherentDomain (z : Sector 1) : (freeEnergy hCE).domain :=
  domainWeyl hCE z (domainVacuum hCE)

theorem coherentDomain_norm (z : Sector 1) :
    ‖(coherentDomain hCE z : Carrier)‖ = 1 := by
  change ‖fullWeyl z vacuum‖ = 1
  rw [(fullWeyl z).norm_map, vacuum_norm]

end RecognitionPhysics.Derivation.Foundation.NativePhotonLoadedRawEnergy
end
