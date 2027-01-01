import RecognitionPhysics.Derivation.Foundation.NativePhotonFockEvolution
import RecognitionPhysics.Derivation.Foundation.NativePhotonExponentialVector

namespace RecognitionPhysics.Derivation.Foundation.NativePreparedChargePhotonReturn
open NativePhotonPhysicalField NativePhotonPhysicalVacuum
open NativePhotonPhysicalEvolution NativePhotonFockEvolution
open NativePhotonCreationEvolution NativePhotonExponentialVector
open MeasureTheory
noncomputable section
set_option maxHeartbeats 800000

theorem free_exponential {CE : ℝ} (hCE : 0 ≤ CE) (t : ℝ) (g : Sector 1) :
    fockEvolution hCE t (exponentialVector g) =
      exponentialVector (evolution hCE 1 t g) := by
  apply lp.ext
  funext n
  change evolution hCE n t (exponentialSector g n) =
    exponentialSector (evolution hCE 1 t g) n
  induction n with
  | zero =>
      apply Subtype.ext
      apply Lp.ext
      filter_upwards [evolution_ae hCE 0 t (exponentialSector g 0)] with k hk
      simpa [exponentialSector, NativePhotonCreationEvolution.sectorPhase,
        NativePhotonDispersion.sectorEnergy] using hk
  | succ n ih =>
      rw [exponentialSector_succ, map_smul, createSector_evolution,
        ih, exponentialSector_succ]

end
end RecognitionPhysics.Derivation.Foundation.NativePreparedChargePhotonReturn
