import RecognitionPhysics.Derivation.Constants.AlphaModelBounds
import Mathlib
import RecognitionPhysics.Derivation.Constants
import RecognitionPhysics.Derivation.Constants.Alpha
import RecognitionPhysics.Derivation.Constants.AlphaDerivation
import RecognitionPhysics.Derivation.Constants.AlphaGenesis.ResummationForcing
import RecognitionPhysics.Derivation.Constants.AlphaGenesis.PatternForcing

namespace RecognitionPhysics.Derivation
namespace Constants
namespace AlphaGenesis

noncomputable section

open Constants.AlphaDerivation

def channelBudget : ℝ := AlphaDerivation.geometric_seed

theorem channelBudget_eq : channelBudget = 4 * Real.pi * 11 :=
  AlphaDerivation.geometric_seed_eq

theorem channelBudget_eq_alpha_seed : channelBudget = Constants.alpha_seed := by
  rw [channelBudget_eq]
  simp [Constants.alpha_seed]

theorem channelBudget_pos : 0 < channelBudget := by
  rw [channelBudget_eq]
  positivity

def spectralLoad : ℝ := Constants.w8_from_eight_tick / channelBudget

theorem spectralLoad_pos : 0 < spectralLoad :=
  div_pos Constants.w8_pos channelBudget_pos

def alphaInvGenesis : ℝ :=
  channelBudget * ResponseWeights.contWeight spectralLoad

theorem alphaInvGenesis_eq_alphaInv : alphaInvGenesis = Constants.alphaInv := by
  unfold alphaInvGenesis spectralLoad
  rw [channelBudget_eq_alpha_seed]
  exact (alphaInv_eq_seed_mul_forced_weight).symm

theorem alphaInvGenesis_band :
    (137.030 : ℝ) < alphaInvGenesis ∧ alphaInvGenesis < (137.039 : ℝ) := by
  rw [alphaInvGenesis_eq_alphaInv]
  obtain ⟨hlo, hhi⟩ := alphaInv_model_bounds
  constructor <;> linarith

structure ChannelBudgetBridge where

  seed_reading :
    channelBudget = AlphaDerivation.solid_angle_Q3 * (AlphaDerivation.passive_field_edges AlphaDerivation.D : ℝ)

def channelBudgetBridge : ChannelBudgetBridge where
  seed_reading := AlphaDerivation.alpha_seed_structural

structure AlphaGenesisCert : Prop where
  channel_budget : channelBudget = 4 * Real.pi * 11
  pattern_forced : ∀ (L : EightTickLadder) (n : ℕ), L.u n = Constants.phi ^ n
  envelope : ∀ k : Fin 8, ¬ k.val = 0 →
    GapWeight.geometricWeight k =
      (Real.sin ((k.val : ℝ) * Real.pi / 8)) ^ 2 *
        ResponseWeights.latticeWeight k.val
  response_forced : ∀ (R : DressingResponse) (ε : ℝ), R.g ε = Real.exp (-ε)
  no_additive : ∀ R : DressingResponse, R.g ≠ fun ε => 1 - ε
  forward_eq : alphaInvGenesis = Constants.alphaInv
  band : (137.030 : ℝ) < alphaInvGenesis ∧ alphaInvGenesis < (137.039 : ℝ)

theorem AlphaGenesisCert.verified_any : AlphaGenesisCert where
  channel_budget := channelBudget_eq
  pattern_forced := fun L n => L.pattern_forced n
  envelope := geometricWeight_eq_sin_mul_forced_measure
  response_forced := fun R ε => R.response_forced ε
  no_additive := fun R => R.no_additive_response
  forward_eq := alphaInvGenesis_eq_alphaInv
  band := alphaInvGenesis_band

end

end AlphaGenesis
end Constants
end RecognitionPhysics.Derivation
