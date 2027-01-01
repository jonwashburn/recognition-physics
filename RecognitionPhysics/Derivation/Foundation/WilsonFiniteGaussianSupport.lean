import RecognitionPhysics.Derivation.Foundation.WilsonGaussianCovarianceRealization
import Mathlib.MeasureTheory.Measure.Support

namespace RecognitionPhysics.Derivation.Foundation.WilsonFiniteGaussianSupport
open MeasureTheory ProbabilityTheory WilsonFiniteGaussianConstruction
open WilsonGaussianCovarianceRealization
open scoped InnerProductSpace BigOperators NNReal
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

theorem add_mem_support_convolution (μ ν : Measure E) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {x y : E} (hx : x ∈ μ.support) (hy : y ∈ ν.support) :
    x + y ∈ (μ ∗ ν).support := by
  rw [Measure.support_eq_forall_isOpen] at hx hy ⊢
  intro U hxy hU
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU (x+y) hxy
  have hxpos := hx (Metric.ball x (ε/2)) (by simp [hε]) Metric.isOpen_ball
  have hypos := hy (Metric.ball y (ε/2)) (by simp [hε]) Metric.isOpen_ball
  rw [Measure.conv, Measure.map_apply (by fun_prop) hU.measurableSet]
  have hs : Metric.ball x (ε/2) ×ˢ Metric.ball y (ε/2) ⊆
      (fun p : E × E => p.1 + p.2) ⁻¹' U := by
    intro p hp
    apply hball
    change dist (p.1+p.2) (x+y) < ε
    have h1 : dist p.1 x < ε/2 := hp.1
    have h2 : dist p.2 y < ε/2 := hp.2
    exact (dist_add_add_le _ _ _ _).trans_lt (by linarith)
  apply lt_of_lt_of_le _ (measure_mono hs)
  rw [Measure.prod_prod]
  exact ENNReal.mul_pos hxpos.ne' hypos.ne'

theorem direction_mem_support (v : E) (a : ℝ) :
    a • v ∈ (directionGaussian v).support := by
  rw [Measure.support_eq_forall_isOpen]
  intro U hav hU
  rw [directionGaussian, Measure.map_apply (by fun_prop) hU.measurableSet]
  have hopen : IsOpen ((directionMap v) ⁻¹' U) := hU.preimage (directionMap v).continuous
  have hne : ((directionMap v) ⁻¹' U).Nonempty := ⟨a, by simpa [directionMap] using hav⟩
  exact (gaussianReal_absolutelyContinuous' 0 (by norm_num : (1:ℝ≥0) ≠ 0)).pos_mono
    ((hopen.measure_pos_iff volume).mpr hne)

theorem span_mem_support (vs : List E) {x : E}
    (hx : x ∈ Submodule.span ℝ {v | v ∈ vs}) :
    x ∈ (finiteGaussian vs).support := by
  classical
  induction vs generalizing x with
  | nil =>
    have hx0 : x = 0 := by simpa using hx
    subst x
    rw [finiteGaussian, Measure.support_eq_forall_isOpen]
    intro U h0 hU
    simp [Measure.dirac_apply' _ hU.measurableSet, h0]
  | cons v vs ih =>
    have hs : {w | w ∈ v :: vs} = insert v {w | w ∈ vs} := by ext; simp
    rw [hs, Submodule.mem_span_insert] at hx
    obtain ⟨a,y,hy,rfl⟩ := hx
    exact add_mem_support_convolution _ _ (direction_mem_support v a) (ih hy)

section PositiveDefinite
variable [FiniteDimensional ℝ E]

theorem positive_covariance_full_support (C : E →ₗ[ℝ] E) (hC : C.IsSymmetric)
    (hpos : ∀ x, x ≠ 0 → 0 < ⟪x,C x⟫_ℝ) (x : E) :
    x ∈ (covarianceGaussian C hC).support := by
  let b := hC.eigenvectorBasis (rfl : Module.finrank ℝ E = Module.finrank ℝ E)
  let S := Submodule.span ℝ {v | v ∈ covarianceDirections C hC}
  have hb (i : Fin (Module.finrank ℝ E)) : b i ∈ S := by
    have hlam : 0 < hC.eigenvalues rfl i := by
      have h := hpos (b i) (b.toBasis.ne_zero i)
      change 0 < ⟪hC.eigenvectorBasis rfl i,C (hC.eigenvectorBasis rfl i)⟫_ℝ at h
      rw [hC.apply_eigenvectorBasis rfl i, inner_smul_right] at h
      simpa using h
    have hroot : Real.sqrt (hC.eigenvalues rfl i) ≠ 0 := (Real.sqrt_pos.2 hlam).ne'
    have hm : Real.sqrt (hC.eigenvalues rfl i) • b i ∈ S := by
      apply Submodule.subset_span
      change _ ∈ List.ofFn (fun j : Fin (Module.finrank ℝ E) =>
        Real.sqrt (hC.eigenvalues rfl j) • hC.eigenvectorBasis rfl j)
      exact List.mem_ofFn.mpr ⟨i,rfl⟩
    have h := S.smul_mem (Real.sqrt (hC.eigenvalues rfl i))⁻¹ hm
    simpa only [smul_smul, inv_mul_cancel₀ hroot, one_smul] using h
  apply span_mem_support
  change x ∈ S
  rw [← b.sum_repr x]
  exact Submodule.sum_mem S (fun i hi => S.smul_mem _ (hb i))

theorem centered_gaussian_full_support (μ : Measure E) [IsGaussian μ]
    (hmean : (∫ x, x ∂μ) = 0) (C : E →ₗ[ℝ] E) (hC : C.IsSymmetric)
    (hpos : ∀ x, x ≠ 0 → 0 < ⟪x,C x⟫_ℝ)
    (hcov : ∀ x y, covarianceBilin μ x y = ⟪x,C y⟫_ℝ)
    (U : Set E) (hU : IsOpen U) (hne : U.Nonempty) : μ U ≠ 0 := by
  have hnonneg (x : E) : 0 ≤ ⟪x,C x⟫_ℝ := by
    by_cases hx : x = 0
    · simp [hx]
    · exact (hpos x hx).le
  have he : μ = covarianceGaussian C hC := by
    apply IsGaussian.ext
    · simpa only [id_eq, hmean] using (covarianceGaussian_mean C hC).symm
    · ext x y
      rw [hcov, covarianceGaussian_covariance C hC hnonneg]
  rw [he]
  obtain ⟨x,hx⟩ := hne
  have hs := positive_covariance_full_support C hC hpos x
  rw [Measure.support_eq_forall_isOpen] at hs
  exact (hs U hx hU).ne'

theorem gaussian_full_support (μ : Measure E) [IsGaussian μ]
    (C : E →ₗ[ℝ] E) (hC : C.IsSymmetric)
    (hpos : ∀ x, x ≠ 0 → 0 < ⟪x,C x⟫_ℝ)
    (hcov : ∀ x y, covarianceBilin μ x y = ⟪x,C y⟫_ℝ)
    (U : Set E) (hU : IsOpen U) (hne : U.Nonempty) : μ U ≠ 0 := by
  let m := ∫ x, x ∂μ
  let ν := covarianceGaussian C hC
  have hnonneg (x : E) : 0 ≤ ⟪x,C x⟫_ℝ := by
    by_cases hx : x = 0
    · simp [hx]
    · exact (hpos x hx).le
  have hmean : (∫ x, x ∂ν.map (fun x => m + x)) = m := by
    rw [integral_map (by fun_prop) (by fun_prop)]
    change (∫ x, m + id x ∂ν) = m
    rw [integral_add (integrable_const m) IsGaussian.integrable_id]
    simp [ν, covarianceGaussian_mean]
  have he : μ = ν.map (fun x => m + x) := by
    apply IsGaussian.ext
    · exact hmean.symm
    · rw [covarianceBilin_map_const_add]
      ext x y
      rw [hcov, covarianceGaussian_covariance C hC hnonneg]
  rw [he, Measure.map_apply (by fun_prop) hU.measurableSet]
  apply centered_gaussian_full_support ν (covarianceGaussian_mean C hC) C hC hpos
    (covarianceGaussian_covariance C hC hnonneg) _ (hU.preimage (by fun_prop))
  obtain ⟨x,hx⟩ := hne
  exact ⟨x-m, by simpa using hx⟩

end PositiveDefinite
end
end RecognitionPhysics.Derivation.Foundation.WilsonFiniteGaussianSupport
