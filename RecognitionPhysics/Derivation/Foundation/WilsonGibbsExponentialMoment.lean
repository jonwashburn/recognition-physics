import RecognitionPhysics.Derivation.Foundation.WilsonFiniteGibbsLaw

namespace RecognitionPhysics.Derivation.Foundation.WilsonGibbsExponentialMoment

open MeasureTheory
open scoped BigOperators
open WilsonFiniteCharacterExpansion
open WilsonFiniteGibbsLaw
noncomputable section

variable {P E : Type*} [Fintype P] [Fintype E] [DecidableEq P]

def loss (A : P → E → ℤ) (x : E → Phase) (p : P) : ℝ :=
  1 - (fourier 1 (flux A x p)).re

theorem action_eq_sum_loss (A : P → E → ℤ) (β : P → ℝ)
    (x : E → Phase) :
    action A β x = ∑ p, β p * loss A x p := by
  rfl

theorem gibbs_exp_loss_eq_partition_ratio
    (A : P → E → ℤ) (β u : P → ℝ) (hβ : ∀ p, 0 ≤ β p) :
    (∫ x : E → Phase,
      Real.exp (∑ p, u p * loss A x p) ∂gibbsLaw A β) =
      partition A (fun p => β p - u p) / partition A β := by
  rw [gibbsLaw_integral A β hβ]
  have hp : partition A β ≠ 0 := (partition_pos A β hβ).ne'
  change (∫ x : E → Phase,
      Real.exp (∑ p, u p * loss A x p) *
        (weight A β x / partition A β) ∂linkHaar) =
      (∫ x : E → Phase, weight A (fun p => β p - u p) x ∂linkHaar) /
        partition A β
  rw [← integral_div]
  apply integral_congr_ae
  refine ae_of_all _ (fun x => ?_)
  unfold weight action loss
  dsimp only
  have hsum :
      (∑ p, u p * (1 - (fourier 1 (flux A x p)).re)) +
          -(∑ p, β p * (1 - (fourier 1 (flux A x p)).re)) =
        -(∑ p, (β p - u p) *
          (1 - (fourier 1 (flux A x p)).re)) := by
    simp only [sub_mul, Finset.sum_sub_distrib]
    ring
  rw [div_eq_mul_inv, ← mul_assoc, ← Real.exp_add, hsum]
  congr 1

theorem gibbs_exp_loss_le_of_partition_ratio
    (A : P → E → ℤ) (β u : P → ℝ) (hβ : ∀ p, 0 ≤ β p)
    (K : ℝ)
    (hK : partition A (fun p => β p - u p) / partition A β ≤ K) :
    (∫ x : E → Phase,
      Real.exp (∑ p, u p * loss A x p) ∂gibbsLaw A β) ≤ K := by
  rw [gibbs_exp_loss_eq_partition_ratio A β u hβ]
  exact hK

end
end RecognitionPhysics.Derivation.Foundation.WilsonGibbsExponentialMoment
