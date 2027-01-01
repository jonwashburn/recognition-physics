import RecognitionPhysics.Derivation.Foundation.WilsonFiniteGaussianConstruction
import Mathlib.Analysis.InnerProductSpace.Spectrum

namespace RecognitionPhysics.Derivation.Foundation.WilsonGaussianCovarianceRealization
open MeasureTheory ProbabilityTheory WilsonFiniteGaussianConstruction
open scoped BigOperators InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def covarianceDirections (C : E →ₗ[ℝ] E) (hC : C.IsSymmetric) : List E :=
  List.ofFn (fun i : Fin (Module.finrank ℝ E) =>
    Real.sqrt (hC.eigenvalues rfl i) • hC.eigenvectorBasis rfl i)

def covarianceGaussian (C : E →ₗ[ℝ] E) (hC : C.IsSymmetric) : Measure E :=
  finiteGaussian (covarianceDirections C hC)

instance covarianceGaussian_isGaussian (C : E →ₗ[ℝ] E) (hC : C.IsSymmetric) :
    IsGaussian (covarianceGaussian C hC) := by
  unfold covarianceGaussian
  infer_instance

theorem eigenvalue_nonneg (C : E →ₗ[ℝ] E) (hC : C.IsSymmetric)
    (hpos : ∀ x, 0 ≤ ⟪x,C x⟫_ℝ) (i : Fin (Module.finrank ℝ E)) :
    0 ≤ hC.eigenvalues rfl i := by
  have h := hpos (hC.eigenvectorBasis rfl i)
  rw [hC.apply_eigenvectorBasis rfl i, inner_smul_right] at h
  simpa using h

theorem covarianceDirections_form (C : E →ₗ[ℝ] E) (hC : C.IsSymmetric)
    (hpos : ∀ x, 0 ≤ ⟪x,C x⟫_ℝ) (x y : E) :
    ((covarianceDirections C hC).map (fun v => ⟪v,x⟫_ℝ * ⟪v,y⟫_ℝ)).sum =
      ⟪x,C y⟫_ℝ := by
  let b := hC.eigenvectorBasis (rfl : Module.finrank ℝ E = Module.finrank ℝ E)
  rw [covarianceDirections, List.map_ofFn, List.sum_ofFn,
    ← b.sum_inner_mul_inner x (C y)]
  apply Finset.sum_congr rfl
  intro i hi
  have he : ⟪b i,C y⟫_ℝ = hC.eigenvalues rfl i * ⟪b i,y⟫_ℝ := by
    simpa only [OrthonormalBasis.repr_apply_apply] using
      hC.eigenvectorBasis_apply_self_apply rfl y i
  rw [he]
  change ⟪Real.sqrt (hC.eigenvalues rfl i) • b i,x⟫_ℝ *
      ⟪Real.sqrt (hC.eigenvalues rfl i) • b i,y⟫_ℝ = _
  simp only [inner_smul_left, conj_trivial]
  change Real.sqrt (hC.eigenvalues rfl i) * ⟪b i,x⟫_ℝ *
      (Real.sqrt (hC.eigenvalues rfl i) * ⟪b i,y⟫_ℝ) =
    ⟪x,b i⟫_ℝ * (hC.eigenvalues rfl i * ⟪b i,y⟫_ℝ)
  calc
    _ = (Real.sqrt (hC.eigenvalues rfl i))^2 *
        (⟪b i,x⟫_ℝ * ⟪b i,y⟫_ℝ) := by ring
    _ = _ := by
      rw [Real.sq_sqrt (eigenvalue_nonneg C hC hpos i)]
      simp only [real_inner_comm (b i) x]
      ring

theorem covarianceGaussian_mean (C : E →ₗ[ℝ] E) (hC : C.IsSymmetric) :
    (∫ x, x ∂covarianceGaussian C hC) = 0 :=
  finiteGaussian_mean _

theorem covarianceGaussian_covariance (C : E →ₗ[ℝ] E) (hC : C.IsSymmetric)
    (hpos : ∀ x, 0 ≤ ⟪x,C x⟫_ℝ) (x y : E) :
    covarianceBilin (covarianceGaussian C hC) x y = ⟪x,C y⟫_ℝ := by
  rw [covarianceGaussian, finiteGaussian_covariance, covarianceDirections_form C hC hpos]

theorem exists_centered_gaussian (C : E →ₗ[ℝ] E) (hC : C.IsSymmetric)
    (hpos : ∀ x, 0 ≤ ⟪x,C x⟫_ℝ) :
    ∃ μ : Measure E, IsGaussian μ ∧ (∫ x, x ∂μ) = 0 ∧
      ∀ x y, covarianceBilin μ x y = ⟪x,C y⟫_ℝ :=
  ⟨covarianceGaussian C hC, inferInstance, covarianceGaussian_mean C hC,
    covarianceGaussian_covariance C hC hpos⟩

end
end RecognitionPhysics.Derivation.Foundation.WilsonGaussianCovarianceRealization
