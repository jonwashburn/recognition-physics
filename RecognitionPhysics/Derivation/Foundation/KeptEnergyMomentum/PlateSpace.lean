import Mathlib
import RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum.PlatePull

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum

open MeasureTheory Set

noncomputable section

theorem gamma_five_halves : Real.Gamma ((3 : ℝ) / 2 + 1) = 3 / 4 * Real.sqrt Real.pi := by
  rw [Real.Gamma_add_one (by norm_num), show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq]
  ring

theorem ball_three : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) = 4 / 3 * Real.pi := by
  have hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by rw [finrank_euclideanSpace, Fintype.card_fin]
  rw [measureReal_def, InnerProductSpace.volume_ball, hd]
  push_cast
  rw [gamma_five_halves]
  have hs : Real.sqrt Real.pi ^ 3 = Real.pi * Real.sqrt Real.pi := by
    rw [pow_succ, Real.sq_sqrt Real.pi_pos.le]
  have hp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  rw [hs, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by positivity)]
  field_simp

theorem radial_three (f : ℝ → ℝ) :
    ∫ x : EuclideanSpace ℝ (Fin 3), f ‖x‖ = 4 * Real.pi * ∫ y in Ioi (0 : ℝ), y ^ 2 * f y := by
  have hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by rw [finrank_euclideanSpace, Fintype.card_fin]
  rw [integral_fun_norm_addHaar volume f, hd, ball_three]
  simp only [nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat, show (3 : ℕ) - 1 = 2 by norm_num]
  ring

theorem plate_energy_space (d : ℝ) (hd : 0 < d) :
    1 / (8 * Real.pi ^ 3) * ∫ x : EuclideanSpace ℝ (Fin 3), Real.log (1 - Real.exp (-(2 * ‖x‖ * d))) = plateEnergy d ∧
      plateEnergy d = -(Real.pi ^ 2 / (720 * d ^ 3)) := by
  refine ⟨?_, plate_energy d hd⟩
  rw [radial_three (fun r => Real.log (1 - Real.exp (-(2 * r * d))))]
  unfold plateEnergy
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  generalize (∫ y in Ioi (0 : ℝ), y ^ 2 * Real.log (1 - Real.exp (-(2 * y * d)))) = I
  field_simp
  ring

end

end RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum
