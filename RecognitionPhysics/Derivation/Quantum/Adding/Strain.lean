import Mathlib
import RecognitionPhysics.Derivation.Gravity.QuantumChannel.AmplitudeLinearForced
import RecognitionPhysics.Derivation.Quantum.Adding.Value

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Quantum.Adding

open RecognitionPhysics.Derivation.Gravity.QuantumChannel.AmplitudeLinearForced

noncomputable def outputCount (R : Signal8 → Signal8) (k : Fin 8) : Signal8 × ℂ → ℝ :=
  laterCount (fun ψ => R ψ k) 1 1

def ChannelPremises (R : Signal8 → Signal8) : Prop :=
  ∀ k, FarEndBlind (outputCount R k) ∧ CommonTurnUnseen (outputCount R k) ∧ NothingWrittenOnTheWay (outputCount R k)

theorem amplitudeLinear_of_premises {R : Signal8 → Signal8} (h : ChannelPremises R) : IsAmplitudeLinear R := by
  have hk : ∀ k, ∃ ℓ : Signal8 →ₗ[ℂ] ℂ, ∀ ψ, R ψ k = ℓ ψ := by
    intro k
    obtain ⟨hF, hT, hW⟩ := h k
    exact value_is_linear one_ne_zero one_ne_zero hF hT hW
  choose ℓ hℓ using hk
  refine ⟨LinearMap.pi ℓ, fun ψ => ?_⟩
  funext k
  rw [LinearMap.pi_apply, hℓ k ψ]

theorem not_densityOnly_of_premises {R : Signal8 → Signal8} (h : ChannelPremises R) {ψ : Signal8} (hψ : R ψ ≠ 0) :
    ¬ IsDensityOnly R :=
  not_isDensityOnly_of_isAmplitudeLinear_of_ne_zero (amplitudeLinear_of_premises h) hψ

theorem densityOnly_reads_the_common_turn {R : Signal8 → Signal8} (hD : IsDensityOnly R) {ψ : Signal8} {k : Fin 8}
    (hψ : R ψ k ≠ 0) : ¬ CommonTurnUnseen (outputCount R k) := by
  intro hT
  have hm : ‖(-1 : ℂ)‖ = 1 := by rw [norm_neg, norm_one]
  have h1 := hT (-1) hm (ψ, R ψ k)
  have hR : R ((-1 : ℂ) • ψ) = R ψ := hD (-1) hm ψ
  simp only [outputCount, laterCount, Prod.smul_mk, one_mul, hR] at h1
  rw [smul_eq_mul, neg_one_mul, add_neg_cancel, Complex.normSq_zero, ← two_mul, Complex.normSq_mul] at h1
  have h2 : Complex.normSq (R ψ k) ≠ 0 := by
    rw [Ne, Complex.normSq_eq_zero]; exact hψ
  have h4 : Complex.normSq (2 : ℂ) = 4 := by norm_num [Complex.normSq_apply]
  rw [h4] at h1
  apply h2
  linarith

end RecognitionPhysics.Derivation.Quantum.Adding
