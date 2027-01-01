import Mathlib
import RecognitionPhysics.Derivation.Constants
import RecognitionPhysics.Derivation.Constants.GapWeight.Formula
import RecognitionPhysics.Derivation.Constants.GapWeight.Projection
import RecognitionPhysics.Derivation.Constants.GapWeight.ProjectionAlgebra

namespace RecognitionPhysics.Derivation
namespace Constants
namespace AlphaGenesis
namespace SecondMomentLoad

open Real
open Constants.GapWeight
open Constants.GapWeight.ProjectionAlgebra

noncomputable section

def minOsc : ℝ := (2 - Real.sqrt 2) / 4

theorem minOsc_nonneg : 0 ≤ minOsc := by
  unfold minOsc
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]

noncomputable def geometricWeight2 (k : Fin 8) : ℝ :=
  if k.val = 0 then 0
  else (Real.sin ((k.val : ℝ) * Real.pi / 8)) ^ 4 * phi ^ (-(k.val : ℤ))

noncomputable def w8_two_candidate : ℝ :=
  Finset.sum (Finset.filter (· ≠ 0) Finset.univ) fun k =>
    phiDFTAmplitude k * geometricWeight2 k

noncomputable def w8_two_projected : ℝ :=
  projectionScale * (w8_two_candidate / phiDFTEnergyTotal)

theorem sin_sq_ge_minOsc (k : Fin 8) (hk : k.val ≠ 0) :
    minOsc ≤ (Real.sin ((k.val : ℝ) * Real.pi / 8)) ^ 2 := by
  have hsqrt_nonneg : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  unfold minOsc
  fin_cases k
  · exact (hk rfl).elim
  · rw [show ((1 : ℕ) : ℝ) * Real.pi / 8 = Real.pi / 8 by push_cast; ring, sin_sq_pi_div_8]
  · rw [show ((2 : ℕ) : ℝ) * Real.pi / 8 = Real.pi / 4 by push_cast; ring, sin_sq_pi_div_4]
    linarith
  · rw [show ((3 : ℕ) : ℝ) * Real.pi / 8 = 3 * Real.pi / 8 by push_cast; ring, sin_sq_3pi_div_8]
    linarith
  · rw [show ((4 : ℕ) : ℝ) * Real.pi / 8 = Real.pi / 2 by push_cast; ring, sin_sq_pi_div_2]
    linarith
  · rw [show ((5 : ℕ) : ℝ) * Real.pi / 8 = 5 * Real.pi / 8 by push_cast; ring, sin_sq_5pi_div_8]
    linarith
  · rw [show ((6 : ℕ) : ℝ) * Real.pi / 8 = 6 * Real.pi / 8 by push_cast; ring, sin_sq_6pi_div_8]
    linarith
  · rw [show ((7 : ℕ) : ℝ) * Real.pi / 8 = 7 * Real.pi / 8 by push_cast; ring, sin_sq_7pi_div_8]

theorem geometricWeight2_ge (k : Fin 8) :
    minOsc * GapWeight.geometricWeight k ≤ geometricWeight2 k := by
  unfold geometricWeight2 GapWeight.geometricWeight
  by_cases hk : k.val = 0
  · simp [hk]
  · simp only [hk, if_false]
    set s : ℝ := Real.sin ((k.val : ℝ) * Real.pi / 8) with hs
    set d : ℝ := phi ^ (-(k.val : ℤ)) with hd
    have hsin : minOsc ≤ s ^ 2 := sin_sq_ge_minOsc k hk
    have hs2 : 0 ≤ s ^ 2 := sq_nonneg s
    have hdpos : 0 ≤ d := le_of_lt (by rw [hd]; exact zpow_pos phi_pos _)
    have h4 : s ^ 4 = s ^ 2 * s ^ 2 := by ring
    have hfac : 0 ≤ (s ^ 2 - minOsc) * (s ^ 2 * d) :=
      mul_nonneg (by linarith) (mul_nonneg hs2 hdpos)
    calc minOsc * (s ^ 2 * d) ≤ (s ^ 2) * (s ^ 2 * d) := by nlinarith [hfac]
      _ = s ^ 4 * d := by rw [h4]; ring

theorem w8_two_candidate_ge :
    minOsc * GapWeight.w8_dft_candidate ≤ w8_two_candidate := by
  unfold w8_two_candidate GapWeight.w8_dft_candidate
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  have hamp : 0 ≤ phiDFTAmplitude k := phiDFTAmplitude_nonneg k
  have hgw := geometricWeight2_ge k
  calc minOsc * (phiDFTAmplitude k * GapWeight.geometricWeight k)
      = phiDFTAmplitude k * (minOsc * GapWeight.geometricWeight k) := by ring
    _ ≤ phiDFTAmplitude k * geometricWeight2 k :=
        mul_le_mul_of_nonneg_left hgw hamp

theorem w8_two_projected_ge :
    minOsc * GapWeight.w8_projected ≤ w8_two_projected := by
  unfold w8_two_projected GapWeight.w8_projected
  have hfac : 0 ≤ projectionScale / phiDFTEnergyTotal := by
    apply div_nonneg
    · rw [projectionScale_eq]; norm_num
    · exact phiDFTEnergyTotal_nonneg
  have hcand := w8_two_candidate_ge
  have e1 : projectionScale * (w8_two_candidate / phiDFTEnergyTotal)
      = (projectionScale / phiDFTEnergyTotal) * w8_two_candidate := by ring
  have e2 : projectionScale * (GapWeight.w8_dft_candidate / phiDFTEnergyTotal)
      = (projectionScale / phiDFTEnergyTotal) * GapWeight.w8_dft_candidate := by ring
  rw [e1, e2]
  calc minOsc * ((projectionScale / phiDFTEnergyTotal) * GapWeight.w8_dft_candidate)
      = (projectionScale / phiDFTEnergyTotal) * (minOsc * GapWeight.w8_dft_candidate) := by ring
    _ ≤ (projectionScale / phiDFTEnergyTotal) * w8_two_candidate :=
        mul_le_mul_of_nonneg_left hcand hfac

theorem minOsc_gt_eighth : (1 : ℝ) / 8 < minOsc := by
  unfold minOsc
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]

end

end SecondMomentLoad
end AlphaGenesis
end Constants
end RecognitionPhysics.Derivation
