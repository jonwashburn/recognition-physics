import Mathlib.Probability.Distributions.Gaussian.CharFun

namespace RecognitionPhysics.Derivation.Foundation.WilsonFiniteGaussianConstruction
open MeasureTheory ProbabilityTheory ContinuousLinearMap
open scoped InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

def directionMap (v : E) : ℝ →L[ℝ] E :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight v

def directionGaussian (v : E) : Measure E :=
  (gaussianReal 0 1).map (directionMap v)

def finiteGaussian : List E → Measure E
  | [] => Measure.dirac 0
  | v :: vs => directionGaussian v ∗ finiteGaussian vs

instance directionGaussian_isGaussian (v : E) : IsGaussian (directionGaussian v) := by
  unfold directionGaussian
  infer_instance

instance finiteGaussian_isGaussian (vs : List E) : IsGaussian (finiteGaussian vs) := by
  induction vs with
  | nil => change IsGaussian (Measure.dirac (0 : E)); infer_instance
  | cons v vs ih =>
    letI := ih
    change IsGaussian (directionGaussian v ∗ finiteGaussian vs)
    infer_instance

def rankOneForm (v : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  (innerSL ℝ v).smulRight (innerSL ℝ v)

def finiteCovarianceForm (vs : List E) : E →L[ℝ] E →L[ℝ] ℝ :=
  (vs.map rankOneForm).sum

theorem finiteCovarianceForm_apply (vs : List E) (x y : E) :
    finiteCovarianceForm vs x y = (vs.map (fun v => ⟪v,x⟫_ℝ * ⟪v,y⟫_ℝ)).sum := by
  induction vs with
  | nil => simp [finiteCovarianceForm]
  | cons v vs ih =>
    simpa [finiteCovarianceForm, rankOneForm] using
      congrArg (fun r : ℝ => ⟪v,x⟫_ℝ * ⟪v,y⟫_ℝ + r) ih

theorem finiteCovarianceForm_posSemidef (vs : List E) :
    (finiteCovarianceForm vs).toBilinForm.IsPosSemidef := by
  constructor
  · constructor
    intro x y
    simp only [ContinuousLinearMap.toBilinForm_apply, finiteCovarianceForm_apply]
    congr 1
    apply List.map_congr_left
    intro v hv
    exact mul_comm _ _
  · constructor
    intro x
    change 0 ≤ finiteCovarianceForm vs x x
    rw [finiteCovarianceForm_apply]
    apply List.sum_nonneg
    intro a ha
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ha
    exact mul_self_nonneg _

theorem directionGaussian_charFunDual (v : E) (L : StrongDual ℝ E) :
    charFunDual (directionGaussian v) L =
      Complex.exp (-((L v : ℂ)^2) / 2) := by
  rw [directionGaussian, charFunDual_map, charFunDual_eq_charFun_map_one,
    gaussianReal_map_continuousLinearMap, charFun_gaussianReal]
  simp [directionMap, neg_div, sq_nonneg]

theorem finiteGaussian_charFunDual (vs : List E) (L : StrongDual ℝ E) :
    charFunDual (finiteGaussian vs) L =
      Complex.exp (-(((vs.map (fun v => (L v)^2)).sum : ℝ) : ℂ) / 2) := by
  induction vs with
  | nil => simp [finiteGaussian]
  | cons v vs ih =>
    rw [finiteGaussian, charFunDual_conv, directionGaussian_charFunDual, ih,
      ← Complex.exp_add]
    congr 1
    simp only [List.map_cons, List.sum_cons, Complex.ofReal_add, Complex.ofReal_pow]
    ring

theorem finiteGaussian_charFun (vs : List E) (x : E) :
    charFun (finiteGaussian vs) x =
      Complex.exp (⟪x,(0:E)⟫_ℝ * Complex.I - finiteCovarianceForm vs x x / 2) := by
  rw [charFun_eq_charFunDual_toDualMap, finiteGaussian_charFunDual]
  simp [finiteCovarianceForm_apply, InnerProductSpace.toDualMap,
    real_inner_comm, pow_two, neg_div]

theorem finiteGaussian_mean (vs : List E) :
    (∫ x, x ∂finiteGaussian vs) = 0 :=
  (gaussian_charFun_congr 0 (finiteCovarianceForm vs)
    (finiteCovarianceForm_posSemidef vs) (finiteGaussian_charFun vs)).1.symm

theorem finiteGaussian_covariance (vs : List E) (x y : E) :
    covarianceBilin (finiteGaussian vs) x y =
      (vs.map (fun v => ⟪v,x⟫_ℝ * ⟪v,y⟫_ℝ)).sum := by
  rw [← (gaussian_charFun_congr 0 (finiteCovarianceForm vs)
    (finiteCovarianceForm_posSemidef vs) (finiteGaussian_charFun vs)).2,
    finiteCovarianceForm_apply]

end
end RecognitionPhysics.Derivation.Foundation.WilsonFiniteGaussianConstruction
