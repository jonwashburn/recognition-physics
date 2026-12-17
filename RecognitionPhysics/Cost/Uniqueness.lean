import Mathlib
import RecognitionPhysics.Cost.Jcost
import RecognitionPhysics.Cost.DAlembert
import RecognitionPhysics.Cost.Classification
import RecognitionPhysics.Cost.FunctionalEquation

/-!
# Uniqueness of the canonical cost

`composition_logCurvature_forces_jcost`: a function `F : ℝ → ℝ` that satisfies
the composition law and has unit log curvature agrees with
`J x = (x + 1/x)/2 - 1` at every positive `x`.

Nothing else is assumed. Normalization `F 1 = 0`, reciprocity
`F x = F (1/x)`, continuity and smoothness are all consequences.

The argument, in log coordinates `H t = F (exp t) + 1`:

1. the two premises force `F 1 = 0`, so `H 0 = 1`;
2. the composition law becomes the d'Alembert equation for `H`;
3. the log curvature makes `H` continuous;
4. continuous d'Alembert solutions are smooth, and even, so `H' 0 = 0`;
5. unit log curvature gives `H'' 0 = 1`;
6. the d'Alembert equation then yields `H'' = H`, whose only solution with
   these initial values is `cosh`.

`jcost_characterization` states the result as an equivalence: the two premises
hold for `F` exactly when `F = J` on the positive reals.
-/

namespace RecognitionPhysics
namespace Cost
namespace FunctionalEquation

open Real

/-- **Uniqueness of the canonical cost.** The composition law and unit log
curvature force `F = J` on the positive reals. -/
theorem composition_logCurvature_forces_jcost
    (F : ℝ → ℝ)
    (hComp : SatisfiesCompositionLaw F)
    (hκ : HasLogCurvature (H F) 1) :
    ∀ x : ℝ, 0 < x → F x = Cost.Jcost x := by
  have hNorm : IsNormalized F := logCurvature_forces_normalized F hComp hκ
  have hN : F 1 = 0 := hNorm
  have hH0 : H F 0 = 1 := by simp [H, G, hN]
  have hCosh : CoshAddIdentity F := (composition_law_equiv_coshAdd F).mp hComp
  have hdA : ∀ t u, H F (t + u) + H F (t - u) = 2 * H F t * H F u := by
    intro t u
    have hG := hCosh t u
    have hgoal :
        (G F (t + u) + 1) + (G F (t - u) + 1) =
          2 * (G F t + 1) * (G F u + 1) := by
      calc
        (G F (t + u) + 1) + (G F (t - u) + 1)
            = (G F (t + u) + G F (t - u)) + 2 := by ring
        _ = (2 * (G F t * G F u) + 2 * (G F t + G F u)) + 2 := by simpa [hG]
        _ = 2 * (G F t + 1) * (G F u + 1) := by ring
    simpa [H] using hgoal
  have hcont : Continuous (H F) :=
    dAlembert_continuous_of_log_curvature (H F) hH0 hdA hκ
  have hsm : ContDiff ℝ ⊤ (H F) := dAlembert_contDiff_top (H F) hH0 hcont hdA
  have heven : Function.Even (H F) := dAlembert_even (H F) hH0 hdA
  have hd0 : deriv (H F) 0 = 0 :=
    even_deriv_at_zero (H F) heven
      (hsm.differentiable (by decide : (⊤ : WithTop ℕ∞) ≠ 0) 0)
  have hd2 : deriv (deriv (H F)) 0 = 1 :=
    deriv2_of_logCurvature (H F) hsm hH0 hd0 hκ
  have hcosh : ∀ t, H F t = Real.cosh t :=
    dAlembert_cosh_of_deriv2 (H F) hH0 hcont hdA hd2
  intro x hx
  have hGc : G F (Real.log x) = Real.cosh (Real.log x) - 1 := by
    have h := hcosh (Real.log x)
    simp only [H] at h
    linarith
  have ht : Real.exp (Real.log x) = x := Real.exp_log hx
  have hJG : G Cost.Jcost (Real.log x) = Real.cosh (Real.log x) - 1 :=
    Jcost_G_eq_cosh_sub_one (Real.log x)
  calc
    F x = F (Real.exp (Real.log x)) := by rw [ht]
    _ = G F (Real.log x) := rfl
    _ = Real.cosh (Real.log x) - 1 := hGc
    _ = G Cost.Jcost (Real.log x) := by simp only [hJG]
    _ = Cost.Jcost (Real.exp (Real.log x)) := by simp [G]
    _ = Cost.Jcost x := by simp [ht]


/-- **Characterization.** A function satisfies the composition law and has unit
log curvature if and only if it agrees with `J` on the positive reals. Both
conditions only read `F` at positive arguments, which is why the conclusion is
stated there. -/
theorem jcost_characterization (F : ℝ → ℝ) :
    (SatisfiesCompositionLaw F ∧ HasLogCurvature (H F) 1) ↔
      ∀ x : ℝ, 0 < x → F x = Cost.Jcost x := by
  constructor
  · rintro ⟨hComp, hκ⟩
    exact composition_logCurvature_forces_jcost F hComp hκ
  · intro hF
    refine ⟨?_, ?_⟩
    · intro x y hx hy
      rw [hF _ (mul_pos hx hy), hF _ (div_pos hx hy), hF x hx, hF y hy]
      exact Jcost_satisfies_composition_law x y hx hy
    · have hfun : H F = H Cost.Jcost := by
        funext t
        simp only [H, G]
        rw [hF _ (Real.exp_pos t)]
      rw [hfun]
      exact jcost_hasLogCurvature_one

end FunctionalEquation
end Cost
end RecognitionPhysics
