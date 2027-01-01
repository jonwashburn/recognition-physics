import RecognitionPhysics.Derivation.Foundation.NativePhotonPhysicalEvolutionPhase
import RecognitionPhysics.Derivation.Foundation.NativePhotonFrequencyFibers

namespace RecognitionPhysics.Derivation.Foundation.NativePreparedChargeShortTimeReturn

open NativePhotonFreeField NativePhotonPhysicalField NativePhotonPhysicalEvolution
open NativePhotonMomentumMeasure NativePhotonDispersion NativePhotonFrequencyFibers
open Filter MeasureTheory
noncomputable section
set_option maxHeartbeats 800000

theorem evolution_ne_self_all_positive {CE : ℝ} (hCE : 0 < CE)
    (t : ℝ) (ht : 0 < t) (β : Sector 1) (hβ : β ≠ 0) :
    evolution hCE.le 1 t β ≠ β := by
  intro heq
  have hraw : (evolution hCE.le 1 t β : RawSector 1) = (β : RawSector 1) :=
    congrArg Subtype.val heq
  have hphase₀ : ∀ᵐ k ∂sectorMeasure 1,
      Complex.exp (Complex.I * (-(t * frequency CE (k 0)) : ℝ)) ≠ 1 :=
    (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin 1 => momentumMeasure)
      (i := 0)) (photon_phase_ae_ne_one hCE ht)
  have hzero : ∀ᵐ k ∂sectorMeasure 1, (β : RawSector 1) k = 0 := by
    filter_upwards [evolution_ae hCE.le 1 t β, hphase₀] with k hevol hphase₀k
    have hphase : Complex.exp (Complex.I * (-(t * sectorEnergy CE 1 k) : ℝ)) ≠ 1 := by
      simpa [sectorEnergy, Fin.sum_univ_one] using hphase₀k
    have hpnt := congrArg (fun f : RawSector 1 => f k) hraw
    change (evolution hCE.le 1 t β : RawSector 1) k = (β : RawSector 1) k at hpnt
    rw [hevol] at hpnt
    have hsmul :
        (Complex.exp (Complex.I * (-(t * sectorEnergy CE 1 k) : ℝ)) - 1) •
          (β : RawSector 1) k = 0 := by
      rw [sub_smul, one_smul, sub_eq_zero.mpr hpnt]
    exact (smul_eq_zero.mp hsmul).resolve_left (sub_ne_zero.mpr hphase)
  have hz : (β : RawSector 1) = 0 := by
    apply Lp.ext
    filter_upwards [hzero] with k hk
    simpa using hk
  exact hβ (Subtype.ext hz)

end
end RecognitionPhysics.Derivation.Foundation.NativePreparedChargeShortTimeReturn
