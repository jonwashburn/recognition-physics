import RecognitionPhysics.Derivation.Foundation.NativePhotonSpatialPointwiseBound

noncomputable section
namespace RecognitionPhysics.Derivation.Foundation.NativePhotonBoundedFiberFamily

open NativePhotonUnboundedDirectSum NativePhotonSpatialPointwiseBound
open scoped ENNReal BigOperators

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem family_memℓp (T : ι → E →L[ℂ] E) {C : ℝ}
    (hC : 0 ≤ C) (hT : ∀ i, ‖T i‖ ≤ C) (ψ : Carrier ι E) :
    Memℓp (fun i => T i (ψ i)) 2 := by
  apply memℓp_gen
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  have hs : Summable (fun i => ‖ψ i‖ ^ (2 : ℕ)) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.memℓp ψ).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  apply Summable.of_nonneg_of_le (fun i => sq_nonneg _) (fun i => ?_)
    (hs.mul_left (C ^ 2))
  have hb : ‖T i (ψ i)‖ ≤ C * ‖ψ i‖ :=
    ((T i).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hT i) (norm_nonneg _))
  simpa only [mul_pow] using
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mpr hb

def familyValue (T : ι → E →L[ℂ] E) (C : ℝ)
    (hC : 0 ≤ C) (hT : ∀ i, ‖T i‖ ≤ C) (ψ : Carrier ι E) : Carrier ι E :=
  ⟨fun i => T i (ψ i), family_memℓp T hC hT ψ⟩

theorem familyValue_apply (T : ι → E →L[ℂ] E) (C : ℝ)
    (hC : 0 ≤ C) (hT : ∀ i, ‖T i‖ ≤ C) (ψ : Carrier ι E) (i : ι) :
    familyValue T C hC hT ψ i = T i (ψ i) := rfl

def familyLinear (T : ι → E →L[ℂ] E) (C : ℝ)
    (hC : 0 ≤ C) (hT : ∀ i, ‖T i‖ ≤ C) : Carrier ι E →ₗ[ℂ] Carrier ι E where
  toFun := familyValue T C hC hT
  map_add' ψ φ := lp.ext (by funext i; exact (T i).map_add _ _)
  map_smul' c ψ := lp.ext (by funext i; exact (T i).map_smul c _)

theorem familyValue_bound (T : ι → E →L[ℂ] E) (C : ℝ)
    (hC : 0 ≤ C) (hT : ∀ i, ‖T i‖ ≤ C) (ψ : Carrier ι E) :
    ‖familyValue T C hC hT ψ‖ ≤ C * ‖ψ‖ := by
  apply norm_le_of_pointwise _ ψ hC
  intro i
  exact ((T i).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (hT i) (norm_nonneg _))

def familyLift (T : ι → E →L[ℂ] E) (C : ℝ)
    (hC : 0 ≤ C) (hT : ∀ i, ‖T i‖ ≤ C) : Carrier ι E →L[ℂ] Carrier ι E :=
  (familyLinear T C hC hT).mkContinuous C (familyValue_bound T C hC hT)

theorem familyLift_apply (T : ι → E →L[ℂ] E) (C : ℝ)
    (hC : 0 ≤ C) (hT : ∀ i, ‖T i‖ ≤ C) (ψ : Carrier ι E) (i : ι) :
    familyLift T C hC hT ψ i = T i (ψ i) := rfl

theorem familyLift_norm (T : ι → E →L[ℂ] E) (C : ℝ)
    (hC : 0 ≤ C) (hT : ∀ i, ‖T i‖ ≤ C) :
    ‖familyLift T C hC hT‖ ≤ C :=
  (familyLift T C hC hT).opNorm_le_bound hC (familyValue_bound T C hC hT)

end RecognitionPhysics.Derivation.Foundation.NativePhotonBoundedFiberFamily
