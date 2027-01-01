import RecognitionPhysics.Derivation.Foundation.NativePhotonUnboundedDirectSum

noncomputable section

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonSpatialPosting

open scoped ENNReal InnerProductSpace BigOperators
open NativePhotonUnboundedDirectSum

variable {ι E : Type*} [DecidableEq ι]
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

variable (e : ι ≃ ι) (U : ι → E ≃ₗᵢ[ℂ] E)

theorem posting_memℓp (ψ : Carrier ι E) :
    Memℓp (fun i => U i (ψ (e.symm i))) 2 := by
  apply memℓp_gen
  simp only [(U _).norm_map]
  exact e.symm.summable_iff.mpr
    ((lp.memℓp ψ).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal))

def post (ψ : Carrier ι E) : Carrier ι E :=
  ⟨fun i => U i (ψ (e.symm i)), posting_memℓp e U ψ⟩

theorem post_apply (ψ : Carrier ι E) (i : ι) : post e U ψ i = U i (ψ (e.symm i)) := rfl

theorem post_norm (ψ : Carrier ι E) : ‖post e U ψ‖ = ‖ψ‖ := by
  rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal),
    lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  simp only [post_apply, (U _).norm_map]
  rw [e.symm.tsum_eq (fun i => ‖ψ i‖ ^ (2 : ℝ≥0∞).toReal)]

def posting : Carrier ι E ≃ₗᵢ[ℂ] Carrier ι E where
  toFun := post e U
  invFun := post e.symm (fun i => (U (e i)).symm)
  left_inv ψ := by
    apply lp.ext
    funext i
    simp only [post_apply, Equiv.symm_symm, Equiv.symm_apply_apply,
      LinearIsometryEquiv.symm_apply_apply]
  right_inv ψ := by
    apply lp.ext
    funext i
    simp only [post_apply, Equiv.symm_symm, Equiv.apply_symm_apply,
      LinearIsometryEquiv.apply_symm_apply]
  map_add' ψ φ := by
    apply lp.ext
    funext i
    exact (U i).map_add _ _
  map_smul' c ψ := by
    apply lp.ext
    funext i
    exact (U i).map_smul c _
  norm_map' := post_norm e U

theorem posting_apply (ψ : Carrier ι E) (i : ι) :
    posting e U ψ i = U i (ψ (e.symm i)) := rfl

theorem posting_symm_apply (ψ : Carrier ι E) (i : ι) :
    (posting e U).symm ψ i = (U (e i)).symm (ψ (e i)) := rfl

theorem posting_reverse_inner (ψ φ : Carrier ι E) :
    inner ℂ (posting e U ψ) φ = inner ℂ ψ ((posting e U).symm φ) := by
  simpa only [LinearIsometryEquiv.apply_symm_apply] using
    (posting e U).inner_map_map ψ ((posting e U).symm φ)

variable {κ : Type*} [Fintype κ]
variable (shift : κ → ι ≃ ι) (unitary : κ → ι → E ≃ₗᵢ[ℂ] E) (weight : κ → ℝ)

def hopping : Carrier ι E →L[ℂ] Carrier ι E :=
  ∑ d, (weight d : ℂ) • ((posting (shift d) (unitary d)).toContinuousLinearEquiv.toContinuousLinearMap +
    (posting (shift d) (unitary d)).symm.toContinuousLinearEquiv.toContinuousLinearMap)

theorem hopping_apply (ψ : Carrier ι E) :
    hopping shift unitary weight ψ = ∑ d, (weight d : ℂ) •
      (posting (shift d) (unitary d) ψ + (posting (shift d) (unitary d)).symm ψ) := by
  simp only [hopping, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.add_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv]

theorem hopping_symmetric (ψ φ : Carrier ι E) :
    inner ℂ (hopping shift unitary weight ψ) φ =
      inner ℂ ψ (hopping shift unitary weight φ) := by
  rw [hopping_apply, hopping_apply, sum_inner, inner_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    inner_add_left, inner_add_right]
  have hf := posting_reverse_inner (shift d) (unitary d) ψ φ
  have hr : inner ℂ ((posting (shift d) (unitary d)).symm ψ) φ =
      inner ℂ ψ (posting (shift d) (unitary d) φ) := by
    simpa only [LinearIsometryEquiv.symm_apply_apply] using
      (posting (shift d) (unitary d)).symm.inner_map_map ψ
        (posting (shift d) (unitary d) φ)
  rw [hf, hr, add_comm]

theorem hopping_norm_le (ψ : Carrier ι E) :
    ‖hopping shift unitary weight ψ‖ ≤ (2 * ∑ d, |weight d|) * ‖ψ‖ := by
  rw [hopping_apply]
  calc
    _ ≤ ∑ d, ‖(weight d : ℂ) • (posting (shift d) (unitary d) ψ +
        (posting (shift d) (unitary d)).symm ψ)‖ := norm_sum_le _ _
    _ ≤ ∑ d, |weight d| * (‖ψ‖ + ‖ψ‖) := by
      apply Finset.sum_le_sum
      intro d _
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      simpa only [LinearIsometryEquiv.norm_map] using
        norm_add_le (posting (shift d) (unitary d) ψ)
          ((posting (shift d) (unitary d)).symm ψ)
    _ = _ := by rw [← Finset.sum_mul]; ring

end RecognitionPhysics.Derivation.Foundation.NativePhotonSpatialPosting
