import Mathlib
import RecognitionPhysics.Derivation.Constants
import RecognitionPhysics.Derivation.Cost.JcostCore

namespace RecognitionPhysics.Derivation
namespace Cost
namespace FrequencyLadder

open Real
open RecognitionPhysics.Derivation.Constants

noncomputable def frequencyRatioCost (r : ℝ) : ℝ := Jcost r

theorem frequencyRatioCost_unit : frequencyRatioCost 1 = 0 := by
  unfold frequencyRatioCost Jcost; simp

theorem frequencyRatioCost_nonneg {r : ℝ} (hr : 0 < r) :
    0 ≤ frequencyRatioCost r :=
  Jcost_nonneg hr

def IsSelfSimilarRatio (r : ℝ) : Prop := r ^ 2 = r + 1

theorem phi_is_self_similar : IsSelfSimilarRatio phi := phi_sq_eq

theorem phi_unique_self_similar {r : ℝ} (hr_pos : 0 < r)
    (hr_ss : IsSelfSimilarRatio r) : r = phi := by
  unfold IsSelfSimilarRatio at hr_ss
  have hphi_sq := phi_sq_eq
  have hphi_pos := phi_pos
  have hphi_gt1 := one_lt_phi
  have hdiff : (r - phi) * (r + phi - 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp hdiff with h | h
  · linarith
  · exfalso; nlinarith

theorem phi_cost_fixed_point : phi = 1 + 1 / phi := by
  have hsq := phi_sq_eq
  have hne := phi_ne_zero
  field_simp at hsq ⊢; linarith

structure PhiHarmonicForced (f : ℝ) where
  harmonic : ℝ
  harmonic_eq : harmonic = f * phi
  ratio_is_phi : harmonic / f = phi
  ratio_self_similar : IsSelfSimilarRatio (harmonic / f)
  ratio_unique : ∀ r > 0, IsSelfSimilarRatio r → r = phi

noncomputable def phi_harmonic_forced {f : ℝ} (hf : 0 < f) : PhiHarmonicForced f where
  harmonic := f * phi
  harmonic_eq := rfl
  ratio_is_phi := by rw [mul_div_cancel_left₀ _ (ne_of_gt hf)]
  ratio_self_similar := by
    rw [mul_div_cancel_left₀ _ (ne_of_gt hf)]
    exact phi_is_self_similar
  ratio_unique := fun r hr_pos hr_ss => phi_unique_self_similar hr_pos hr_ss

end FrequencyLadder
end Cost
end RecognitionPhysics.Derivation
