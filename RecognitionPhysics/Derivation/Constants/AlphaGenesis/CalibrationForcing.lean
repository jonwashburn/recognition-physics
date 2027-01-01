import Mathlib
import RecognitionPhysics.Derivation.Constants
import RecognitionPhysics.Derivation.Constants.AlphaGenesis.ResummationForcing
import RecognitionPhysics.Derivation.Constants.AlphaGenesis.PatternForcing
import RecognitionPhysics.Derivation.Constants.AlphaGenesis.LoopCertificate

namespace RecognitionPhysics.Derivation
namespace Constants
namespace AlphaGenesis

noncomputable section

open ResponseWeights

structure SelfSimilarDressing where

  g : ℝ → ℝ

  factorizes : ResponseWeights.Factorizes g

  antitone : AntitoneOn g (Set.Ici 0)

  step_self_similar : g 1 = 1 / (1 + g 1)

namespace SelfSimilarDressing

variable (D : SelfSimilarDressing)

theorem step_eq_sq : D.g 1 = D.g (1/2) ^ 2 := by
  have h := D.factorizes (1/2) (1/2) (by norm_num) (by norm_num)
  have h1 : (1/2 : ℝ) + 1/2 = 1 := by norm_num
  rw [h1] at h
  rw [h]
  ring

theorem step_nonneg : 0 ≤ D.g 1 := by
  rw [D.step_eq_sq]
  exact sq_nonneg _

theorem step_ne_zero : D.g 1 ≠ 0 := by
  intro h0
  have hbal := D.step_self_similar
  rw [h0] at hbal
  norm_num at hbal

theorem step_pos : 0 < D.g 1 :=
  lt_of_le_of_ne D.step_nonneg (Ne.symm D.step_ne_zero)

theorem step_forced : D.g 1 = 1 / Constants.phi := by
  set ρ := D.g 1 with hρdef
  have hpos : 0 < ρ := D.step_pos
  have hbal : ρ = 1 / (1 + ρ) := D.step_self_similar
  have hsum_pos : 0 < 1 + ρ := by linarith
  have hsum_ne : (1 + ρ) ≠ 0 := ne_of_gt hsum_pos

  have hmul : ρ * (1 + ρ) = 1 := by
    calc ρ * (1 + ρ) = (1 / (1 + ρ)) * (1 + ρ) := by rw [← hbal]
    _ = 1 := by field_simp
  have hquad : ρ ^ 2 + ρ - 1 = 0 := by nlinarith [hmul]

  have hφ : Constants.phi ^ 2 = Constants.phi + 1 := Constants.phi_sq_eq
  have hφpos : 0 < Constants.phi := Constants.phi_pos
  have hφne : Constants.phi ≠ 0 := ne_of_gt hφpos
  have hinv_pos : 0 < 1 / Constants.phi := by positivity
  have hinv_quad : (1 / Constants.phi) ^ 2 + (1 / Constants.phi) - 1 = 0 := by
    field_simp
    nlinarith [hφ]

  have hfactor : (ρ - 1 / Constants.phi) * (ρ + 1 / Constants.phi + 1) = 0 := by
    linear_combination hquad - hinv_quad
  have hsum2_pos : 0 < ρ + 1 / Constants.phi + 1 := by linarith
  rcases mul_eq_zero.mp hfactor with h | h
  · linarith [sub_eq_zero.mp h]
  · linarith

theorem response_forced : ∀ t : ℝ, 0 ≤ t →
    D.g t = ResponseWeights.contWeight t := by
  intro t ht
  have hstep : D.g 1 = ResponseWeights.rho := by
    rw [D.step_forced]
    rfl
  exact ResponseWeights.continuum_weight_forced
    D.factorizes D.antitone hstep t ht

def canonical : SelfSimilarDressing where
  g := ResponseWeights.contWeight
  factorizes := ResponseWeights.contWeight_satisfies_premises.1
  antitone := ResponseWeights.contWeight_satisfies_premises.2.1
  step_self_similar := by
    have h1 : ResponseWeights.contWeight 1 =
        ResponseWeights.rho :=
      ResponseWeights.contWeight_satisfies_premises.2.2
    rw [h1]
    unfold ResponseWeights.rho
    have hphi := Constants.phi_pos
    have hsq := Constants.phi_sq_eq
    have hsum_pos : (0 : ℝ) < 1 + 1 / Constants.phi := by positivity
    field_simp
    nlinarith [hsq]

theorem natural_display (R : DressingResponse) (D : SelfSimilarDressing)
    (t : ℝ) (ht : 0 ≤ t) :
    R.g (Real.log Constants.phi * t) = D.g t := by
  rw [response_is_forced_measure R t, D.response_forced t ht]

theorem alphaInvGenesis_from_selfSimilar (D : SelfSimilarDressing) :
    alphaInvGenesis = channelBudget * D.g spectralLoad := by
  unfold alphaInvGenesis
  rw [D.response_forced spectralLoad (le_of_lt spectralLoad_pos)]

end SelfSimilarDressing

structure CalibrationForcingCert : Prop where
  step_forced : ∀ D : SelfSimilarDressing, D.g 1 = 1 / Constants.phi
  measure_on_loads : ∀ (D : SelfSimilarDressing) (t : ℝ), 0 ≤ t →
    D.g t = ResponseWeights.contWeight t
  natural_display : ∀ (R : DressingResponse) (D : SelfSimilarDressing) (t : ℝ), 0 ≤ t →
    R.g (Real.log Constants.phi * t) = D.g t
  forward_from_dressing : ∀ D : SelfSimilarDressing,
    alphaInvGenesis = channelBudget * D.g spectralLoad

theorem CalibrationForcingCert.verified_any : CalibrationForcingCert where
  step_forced := fun D => D.step_forced
  measure_on_loads := fun D t ht => D.response_forced t ht
  natural_display := fun R D t ht => SelfSimilarDressing.natural_display R D t ht
  forward_from_dressing := fun D => SelfSimilarDressing.alphaInvGenesis_from_selfSimilar D

end

end AlphaGenesis
end Constants
end RecognitionPhysics.Derivation
