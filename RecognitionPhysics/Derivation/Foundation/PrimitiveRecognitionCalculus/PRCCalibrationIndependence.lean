import Mathlib
import RecognitionPhysics.Derivation.Cost
import RecognitionPhysics.Derivation.Cost.FunctionalEquation
import RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus.PRCCalibrationTarget

namespace RecognitionPhysics.Derivation
namespace Foundation
namespace PrimitiveRecognitionCalculus
namespace Calibration

noncomputable def costLambda (c x : ℝ) : ℝ := (x ^ c + x ^ (-c)) / 2 - 1

theorem costLambda_eq_cosh (c : ℝ) {x : ℝ} (hx : 0 < x) :
    costLambda c x = Real.cosh (c * Real.log x) - 1 := by
  have h1 : x ^ c = Real.exp (c * Real.log x) := by
    rw [Real.rpow_def_of_pos hx c, mul_comm]
  have h2 : x ^ (-c) = Real.exp (-(c * Real.log x)) := by
    rw [Real.rpow_def_of_pos hx (-c)]
    congr 1
    ring
  unfold costLambda
  rw [h1, h2, Real.cosh_eq]

theorem costLambda_unit0 (c : ℝ) : costLambda c 1 = 0 := by
  rw [costLambda_eq_cosh c one_pos, Real.log_one, mul_zero, Real.cosh_zero]
  norm_num

theorem costLambda_symm (c : ℝ) {x : ℝ} (hx : 0 < x) :
    costLambda c x = costLambda c x⁻¹ := by
  have hxinv : 0 < x⁻¹ := inv_pos.mpr hx
  rw [costLambda_eq_cosh c hx, costLambda_eq_cosh c hxinv, Real.log_inv, mul_neg,
    Real.cosh_neg]

theorem costLambda_isCostRequirements (c : ℝ) :
    Cost.CostRequirements (fun x => costLambda c x) where
  symmetric := fun {_} hx => costLambda_symm c hx
  unit0 := costLambda_unit0 c

theorem costLambda_continuousOn (c : ℝ) :
    ContinuousOn (fun x => costLambda c x) (Set.Ioi 0) := by
  have hlog : ContinuousOn Real.log (Set.Ioi 0) :=
    Real.continuousOn_log.mono (fun x hx => ne_of_gt hx)
  have hmul : ContinuousOn (fun x => c * Real.log x) (Set.Ioi 0) :=
    continuousOn_const.mul hlog
  have hcosh : ContinuousOn (fun x => Real.cosh (c * Real.log x) - 1) (Set.Ioi 0) := by
    apply ContinuousOn.sub _ continuousOn_const
    exact Real.continuous_cosh.comp_continuousOn hmul
  exact hcosh.congr (fun x hx => costLambda_eq_cosh c hx)

theorem costLambda_one_eq_Jcost {x : ℝ} (hx : 0 < x) :
    costLambda 1 x = Cost.Jcost x := by
  rw [costLambda_eq_cosh 1 hx, one_mul]
  show Real.cosh (Real.log x) - 1 = (x + x⁻¹) / 2 - 1
  exact costLambda_one_eq_J x hx

theorem costLambda_inj {c d : ℝ} (hc : 0 < c) (hd : 0 < d)
    (h : (fun x => costLambda c x) = (fun x => costLambda d x)) : c = d := by
  apply clog_inj hc hd
  funext t
  have hexp : (0 : ℝ) < Real.exp t := Real.exp_pos t
  have hval := congrFun h (Real.exp t)
  simp only at hval
  rw [costLambda_eq_cosh c hexp, costLambda_eq_cosh d hexp, Real.log_exp] at hval
  exact hval

theorem calibration_unit_not_forced_by_cost_laws :
    (∀ c : ℝ, Cost.CostRequirements (fun x => costLambda c x))
      ∧ (∀ c d : ℝ, 0 < c → 0 < d →
          (fun x => costLambda c x) = (fun x => costLambda d x) → c = d)
      ∧ (∀ x : ℝ, 0 < x → costLambda 1 x = Cost.Jcost x)
      ∧ (∃ c d : ℝ, 0 < c ∧ 0 < d ∧ c ≠ d
            ∧ Cost.CostRequirements (fun x => costLambda c x)
            ∧ Cost.CostRequirements (fun x => costLambda d x)
            ∧ (fun x => costLambda c x) ≠ (fun x => costLambda d x)) := by
  refine ⟨fun c => costLambda_isCostRequirements c,
          fun c d hc hd h => costLambda_inj hc hd h,
          fun x hx => costLambda_one_eq_Jcost hx,
          ⟨1, 2, one_pos, two_pos, by norm_num,
           costLambda_isCostRequirements 1, costLambda_isCostRequirements 2, ?_⟩⟩
  intro h
  have h12 : (1 : ℝ) = 2 := costLambda_inj one_pos two_pos h
  norm_num at h12

theorem G_costLambda (c t : ℝ) :
    Cost.FunctionalEquation.G (fun x => costLambda c x) t = Real.cosh (c * t) - 1 := by
  show costLambda c (Real.exp t) = Real.cosh (c * t) - 1
  rw [costLambda_eq_cosh c (Real.exp_pos t), Real.log_exp]

theorem costLambda_coshAddIdentity (c : ℝ) :
    Cost.FunctionalEquation.CoshAddIdentity (fun x => costLambda c x) := by
  intro t u
  simp only [G_costLambda]
  have e1 : c * (t + u) = c * t + c * u := by ring
  have e2 : c * (t - u) = c * t - c * u := by ring
  rw [e1, e2, Real.cosh_add, Real.cosh_sub]
  ring

theorem costLambda_isReciprocalCost (c : ℝ) :
    Cost.FunctionalEquation.IsReciprocalCost (fun x => costLambda c x) :=
  fun _ hx => costLambda_symm c hx

theorem costLambda_isNormalized (c : ℝ) :
    Cost.FunctionalEquation.IsNormalized (fun x => costLambda c x) :=
  costLambda_unit0 c

theorem costLambda_satisfiesCompositionLaw (c : ℝ) :
    Cost.FunctionalEquation.SatisfiesCompositionLaw (fun x => costLambda c x) :=
  (Cost.FunctionalEquation.composition_law_equiv_coshAdd _).mpr (costLambda_coshAddIdentity c)

theorem costLambda_isCalibrated_iff {c : ℝ} (hc : 0 < c) :
    Cost.FunctionalEquation.IsCalibrated (fun x => costLambda c x) ↔ c = 1 := by
  have hG : Cost.FunctionalEquation.G (fun x => costLambda c x)
      = fun t => Real.cosh (c * t) - 1 := by
    funext t; exact G_costLambda c t
  unfold Cost.FunctionalEquation.IsCalibrated
  rw [hG]
  exact curvature_one_iff_J hc

theorem calibration_is_the_only_hypothesis_pinning_J :
    (∀ c : ℝ,
        Cost.FunctionalEquation.IsReciprocalCost (fun x => costLambda c x)
          ∧ Cost.FunctionalEquation.IsNormalized (fun x => costLambda c x)
          ∧ Cost.FunctionalEquation.SatisfiesCompositionLaw (fun x => costLambda c x)
          ∧ ContinuousOn (fun x => costLambda c x) (Set.Ioi 0))
      ∧ (∀ c : ℝ, 0 < c →
          (Cost.FunctionalEquation.IsCalibrated (fun x => costLambda c x) ↔ c = 1))
      ∧ (∃ c d : ℝ, 0 < c ∧ 0 < d ∧ c ≠ d
            ∧ (fun x => costLambda c x) ≠ (fun x => costLambda d x)) := by
  refine ⟨fun c => ⟨costLambda_isReciprocalCost c, costLambda_isNormalized c,
            costLambda_satisfiesCompositionLaw c, costLambda_continuousOn c⟩,
          fun c hc => costLambda_isCalibrated_iff hc, ?_⟩
  refine ⟨1, 2, one_pos, two_pos, by norm_num, ?_⟩
  intro h
  have h12 : (1 : ℝ) = 2 := costLambda_inj one_pos two_pos h
  norm_num at h12

end Calibration
end PrimitiveRecognitionCalculus
end Foundation
end RecognitionPhysics.Derivation
