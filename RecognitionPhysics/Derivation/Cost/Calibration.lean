import Mathlib
import RecognitionPhysics.Derivation.Cost

namespace RecognitionPhysics.Derivation
namespace Cost

open Real

lemma Jlog_eq_cosh (t : ℝ) : Jlog t = Real.cosh t - 1 := Jlog_as_cosh t

lemma hasDerivAt_Jlog_new (t : ℝ) : HasDerivAt Jlog (sinh t) t := by
  have heq : Jlog = fun s => cosh s - 1 := by
    funext s
    exact Jlog_eq_cosh s
  rw [heq]
  exact (hasDerivAt_cosh t).sub_const 1

lemma deriv_Jlog (t : ℝ) : deriv Jlog t = sinh t := by
  exact (hasDerivAt_Jlog_new t).deriv

lemma deriv2_Jlog (t : ℝ) : deriv (deriv Jlog) t = cosh t := by
  have h1 : deriv Jlog = sinh := by
    funext s; exact deriv_Jlog s
  rw [h1]
  exact (hasDerivAt_sinh t).deriv

theorem Jlog_second_deriv_at_zero : deriv (deriv Jlog) 0 = 1 := by
  rw [deriv2_Jlog]
  exact cosh_zero

theorem Jlog_unit_curvature : deriv (deriv Jlog) 0 = 1 :=
  Jlog_second_deriv_at_zero

lemma Jcost_comp_exp_eq_Jlog : (fun t : ℝ => Jcost (Real.exp t)) = Jlog := rfl

theorem Jcost_comp_exp_second_deriv_at_zero :
    deriv (deriv (fun t : ℝ => Jcost (Real.exp t))) 0 = 1 := by

  have h : (fun t : ℝ => Jcost (Real.exp t)) = Jlog := rfl
  rw [h]
  exact Jlog_second_deriv_at_zero

class UnitCurvature (F : ℝ → ℝ) : Prop where
  second_deriv_at_identity : deriv (deriv (F ∘ exp)) 0 = 1

instance : UnitCurvature Jcost where
  second_deriv_at_identity := Jcost_comp_exp_second_deriv_at_zero

end Cost
end RecognitionPhysics.Derivation
