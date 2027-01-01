import RecognitionPhysics.Derivation.Foundation.NativePhotonCreation
import RecognitionPhysics.Derivation.Foundation.NativePhotonPhysicalVacuum

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonCreationVacuum

open MeasureTheory
open NativePhotonDispersion NativePhotonMomentumMeasure NativePhotonFreeField
open NativePhotonPolarizationTensor NativePhotonTensorInsertion
open NativePhotonSymmetrization NativePhotonCreation

noncomputable section

theorem insert_vacuum (g : RawSector 1) : insert 0 g NativePhotonVacuum.vacuumSector = g := by
  have ht : MeasurePreserving (fun k : Fin (0 + 1) → Momentum => fun i => k i.succ)
      (sectorMeasure (0 + 1)) (sectorMeasure 0) :=
    measurePreserving_snd.comp (headTail_preserves 0)
  have hv := ht.quasiMeasurePreserving.ae NativePhotonVacuum.vacuumSector_ae
  apply Lp.ext
  filter_upwards [insert_ae 0 g NativePhotonVacuum.vacuumSector, hv] with k hi hv
  rw [hi]
  ext p
  rw [polarizationInsert_apply, hv, NativePhotonVacuum.vacuumAmplitude_apply, mul_one]
  have hk : (fun _ : Fin 1 => k 0) = k := by
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rfl
  have hp : (fun _ : Fin 1 => p 0) = p := by
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rfl
  rw [hk, hp]

set_option synthInstance.maxHeartbeats 200000 in
theorem createSector_vacuum (g : NativePhotonPhysicalField.Sector 1) :
    createSector 0 g NativePhotonPhysicalVacuum.vacuumSector = g := by
  simp only [createSector, ContinuousLinearMap.smul_apply, Nat.cast_zero, zero_add,
    Real.sqrt_one, Complex.ofReal_one, one_smul]
  apply Subtype.ext
  change symmetrizer 1 (insert 0 (g : RawSector 1) NativePhotonVacuum.vacuumSector) =
    (g : RawSector 1)
  rw [insert_vacuum, symmetrizer_fixes 1 g g.property.1]

theorem createSector_vacuum_norm (g : NativePhotonPhysicalField.Sector 1) :
    ‖createSector 0 g NativePhotonPhysicalVacuum.vacuumSector‖ = ‖g‖ := by
  rw [createSector_vacuum]

end
end RecognitionPhysics.Derivation.Foundation.NativePhotonCreationVacuum
