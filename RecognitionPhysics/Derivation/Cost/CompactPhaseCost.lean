import Mathlib
import RecognitionPhysics.Derivation.Cost.ChebyshevDescent

namespace RecognitionPhysics.Derivation
namespace Cost
namespace CompactPhaseCost

open Filter Topology
open FunctionalEquation

noncomputable section

noncomputable def compactCharacter (θ : ℝ) : ℝ := Real.cos θ

noncomputable def compactPhaseCost (θ : ℝ) : ℝ := 1 - Real.cos θ

noncomputable def hyperbolicPhaseCost (θ : ℝ) : ℝ := Real.cosh θ - 1

def HasCompactQuadraticCalibration (K : ℝ → ℝ) : Prop :=
  Tendsto (fun θ : ℝ => 2 * K θ / θ ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝 1)

structure FundamentalCompactCharacter (H : ℝ → ℝ) : Prop where
  dAlembert :
    ∀ θ φ : ℝ, H (θ + φ) + H (θ - φ) = 2 * H θ * H φ
  period_two_pi :
    ∀ θ : ℝ, H (θ + 2 * Real.pi) = H θ
  nonconstant :
    ∃ θ : ℝ, H θ ≠ H 0
  fundamental_germ :
    HasLogCurvature H (-1)

theorem fundamentalCompactCharacter_eq_cos
    {H : ℝ → ℝ} (hH : FundamentalCompactCharacter H) :
    ∀ θ : ℝ, H θ = Real.cos θ := by
  have h := dAlembert_logCurvature_nonpos_forces_cos H
    (by norm_num : (-1 : ℝ) ≤ 0) hH.dAlembert hH.fundamental_germ
  intro θ
  simpa using h θ

theorem compactCharacter_is_fundamental :
    FundamentalCompactCharacter compactCharacter := by
  refine
    { dAlembert := ?_
      period_two_pi := ?_
      nonconstant := ?_
      fundamental_germ := ?_ }
  · intro θ φ
    simp only [compactCharacter, Real.cos_add, Real.cos_sub]
    ring
  · intro θ
    simp [compactCharacter, Real.cos_add_two_pi]
  · refine ⟨Real.pi, ?_⟩
    rw [ne_eq, compactCharacter, Real.cos_pi, compactCharacter, Real.cos_zero]
    norm_num
  · simpa [compactCharacter] using cos_hasLogCurvature_neg_one

@[simp] theorem compactPhaseCost_zero :
    compactPhaseCost 0 = 0 := by
  simp [compactPhaseCost]

theorem compactPhaseCost_nonneg (θ : ℝ) :
    0 ≤ compactPhaseCost θ := by
  dsimp [compactPhaseCost]
  linarith [Real.cos_le_one θ]

theorem compactPhaseCost_even (θ : ℝ) :
    compactPhaseCost (-θ) = compactPhaseCost θ := by
  simp [compactPhaseCost, Real.cos_neg]

theorem compactPhaseCost_periodic (θ : ℝ) :
    compactPhaseCost (θ + 2 * Real.pi) = compactPhaseCost θ := by
  simp [compactPhaseCost, Real.cos_add_two_pi]

theorem compactPhaseCost_eq_zero_iff (θ : ℝ) :
    compactPhaseCost θ = 0 ↔
      ∃ n : ℤ, θ = (n : ℝ) * (2 * Real.pi) := by
  unfold compactPhaseCost
  constructor
  · intro h
    have hcos : Real.cos θ = 1 := by linarith
    obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff θ).mp hcos
    exact ⟨n, hn.symm⟩
  · rintro ⟨n, rfl⟩
    have h := Real.cos_int_mul_two_pi n
    linarith

theorem compactPhaseCost_pos_of_not_period (θ : ℝ)
    (hθ : ¬ ∃ n : ℤ, θ = (n : ℝ) * (2 * Real.pi)) :
    0 < compactPhaseCost θ := by
  rcases lt_or_eq_of_le (compactPhaseCost_nonneg θ) with hpos | hzero
  · exact hpos
  · exact absurd ((compactPhaseCost_eq_zero_iff θ).mp hzero.symm) hθ

theorem compactPhaseCost_composition (θ φ : ℝ) :
    compactPhaseCost (θ + φ) + compactPhaseCost (θ - φ)
      = 2 * compactPhaseCost θ + 2 * compactPhaseCost φ
        - 2 * compactPhaseCost θ * compactPhaseCost φ := by
  simp only [compactPhaseCost, Real.cos_add, Real.cos_sub]
  ring

theorem compactPhaseCost_calibrated :
    HasCompactQuadraticCalibration compactPhaseCost := by
  have hneg :
      Tendsto
        (fun θ : ℝ => -(2 * (Real.cos θ - 1) / θ ^ 2))
        (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
    simpa using cos_hasLogCurvature_neg_one.neg
  unfold HasCompactQuadraticCalibration
  refine Tendsto.congr' ?_ hneg
  filter_upwards with θ
  simp only [compactPhaseCost]
  ring

theorem compactPhaseCost_le_quadratic (θ : ℝ) :
    compactPhaseCost θ ≤ θ ^ 2 / 2 := by
  dsimp [compactPhaseCost]
  have h := Real.one_sub_sq_div_two_le_cos (x := θ)
  linarith

theorem hyperbolicPhaseCost_not_periodic :
    ¬ (∀ θ : ℝ,
      hyperbolicPhaseCost (θ + 2 * Real.pi) = hyperbolicPhaseCost θ) := by
  intro hperiod
  have h0 := hperiod 0
  have hne : (2 * Real.pi : ℝ) ≠ 0 :=
    mul_ne_zero two_ne_zero (ne_of_gt Real.pi_pos)
  have hgt : 1 < Real.cosh (2 * Real.pi) :=
    Real.one_lt_cosh.mpr hne
  simp only [hyperbolicPhaseCost, zero_add, Real.cosh_zero] at h0
  linarith

theorem compactPhaseCost_not_pi_periodic :
    ¬ (∀ θ : ℝ,
      compactPhaseCost (θ + Real.pi) = compactPhaseCost θ) := by
  intro hperiod
  have h0 := hperiod 0
  norm_num [compactPhaseCost] at h0

structure CompactPhaseCostCert : Prop where
  fundamental_character :
    FundamentalCompactCharacter compactCharacter
  nonnegative :
    ∀ θ : ℝ, 0 ≤ compactPhaseCost θ
  even :
    ∀ θ : ℝ, compactPhaseCost (-θ) = compactPhaseCost θ
  periodic :
    ∀ θ : ℝ,
      compactPhaseCost (θ + 2 * Real.pi) = compactPhaseCost θ
  exact_zero_set :
    ∀ θ : ℝ, compactPhaseCost θ = 0 ↔
      ∃ n : ℤ, θ = (n : ℝ) * (2 * Real.pi)
  composition :
    ∀ θ φ : ℝ,
      compactPhaseCost (θ + φ) + compactPhaseCost (θ - φ)
        = 2 * compactPhaseCost θ + 2 * compactPhaseCost φ
          - 2 * compactPhaseCost θ * compactPhaseCost φ
  calibrated :
    HasCompactQuadraticCalibration compactPhaseCost
  quadratic_bound :
    ∀ θ : ℝ, compactPhaseCost θ ≤ θ ^ 2 / 2
  hyperbolic_decoy_fails :
    ¬ (∀ θ : ℝ,
      hyperbolicPhaseCost (θ + 2 * Real.pi) = hyperbolicPhaseCost θ)
  half_turn_mutation_fails :
    ¬ (∀ θ : ℝ,
      compactPhaseCost (θ + Real.pi) = compactPhaseCost θ)

theorem compact_phase_cost_cert : CompactPhaseCostCert where
  fundamental_character := compactCharacter_is_fundamental
  nonnegative := compactPhaseCost_nonneg
  even := compactPhaseCost_even
  periodic := compactPhaseCost_periodic
  exact_zero_set := compactPhaseCost_eq_zero_iff
  composition := compactPhaseCost_composition
  calibrated := compactPhaseCost_calibrated
  quadratic_bound := compactPhaseCost_le_quadratic
  hyperbolic_decoy_fails := hyperbolicPhaseCost_not_periodic
  half_turn_mutation_fails := compactPhaseCost_not_pi_periodic

end

end CompactPhaseCost
end Cost
end RecognitionPhysics.Derivation
