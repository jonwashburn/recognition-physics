import RecognitionPhysics.Derivation.Constants.ExtremumResidualStability

namespace RecognitionPhysics.Derivation
namespace Constants
namespace ResidualNearApproximantDiameter

open PlanckScaleMatching
open ExtremumResidualStability

theorem residual_near_approximants_diameter
    (ε : ℝ) (hε : 0 ≤ ε)
    (lam₁ lam₂ : ℝ) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (hnear₁ : |J_curv lam₁ - J_bit_val| ≤ ε)
    (hnear₂ : |J_curv lam₂ - J_bit_val| ≤ ε) :
    ∀ μ : ℝ, 0 < μ → J_curv μ = J_bit_val →
      |lam₁ - lam₂| ≤ ε / μ := by
  intro μ hμ hμeq

  have hbound₁ :=
    extremum_residual_stability ε hε lam₁ hlam₁ hnear₁ μ hμ hμeq
  have hbound₂ :=
    extremum_residual_stability ε hε lam₂ hlam₂ hnear₂ μ hμ hμeq

  have hsharp₁ : |lam₁ - μ| ≤ ε / (2 * μ) := by
    have hden : 0 < 2 * (lam₁ + μ) := by nlinarith
    have hdenμ : 0 < 2 * μ := by nlinarith
    have hle_den : 2 * μ ≤ 2 * (lam₁ + μ) := by nlinarith [le_of_lt hlam₁]
    have hstep : ε / (2 * (lam₁ + μ)) ≤ ε / (2 * μ) :=
      div_le_div_of_nonneg_left hε hdenμ hle_den
    exact le_trans hbound₁ hstep
  have hsharp₂ : |lam₂ - μ| ≤ ε / (2 * μ) := by
    have hden : 0 < 2 * (lam₂ + μ) := by nlinarith
    have hdenμ : 0 < 2 * μ := by nlinarith
    have hle_den : 2 * μ ≤ 2 * (lam₂ + μ) := by nlinarith [le_of_lt hlam₂]
    have hstep : ε / (2 * (lam₂ + μ)) ≤ ε / (2 * μ) :=
      div_le_div_of_nonneg_left hε hdenμ hle_den
    exact le_trans hbound₂ hstep

  have htri : |lam₁ - lam₂| ≤ |lam₁ - μ| + |lam₂ - μ| := by
    simpa [abs_sub_comm μ lam₂] using abs_sub_le lam₁ μ lam₂
  have hsum : |lam₁ - μ| + |lam₂ - μ| ≤ ε / (2 * μ) + ε / (2 * μ) :=
    add_le_add hsharp₁ hsharp₂
  have hcombine : ε / (2 * μ) + ε / (2 * μ) = ε / μ := by
    have hμne : μ ≠ 0 := hμ.ne'
    field_simp [hμne]
    ring
  calc
    |lam₁ - lam₂| ≤ |lam₁ - μ| + |lam₂ - μ| := htri
    _ ≤ ε / (2 * μ) + ε / (2 * μ) := hsum
    _ = ε / μ := hcombine

end ResidualNearApproximantDiameter
end Constants
end RecognitionPhysics.Derivation
