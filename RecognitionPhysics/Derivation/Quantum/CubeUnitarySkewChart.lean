import RecognitionPhysics.Derivation.Quantum.CubeExactTangentLie
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

noncomputable section
namespace RecognitionPhysics.Derivation.Quantum.CubeUnitarySkewChart
variable {D : Type*} [CStarAlgebra D] [Nontrivial D]

instance skewNormedSpace : NormedSpace ℝ (skewAdjoint D) where
  norm_smul_le c X := by
    change ‖c • (X : D)‖ ≤ ‖c‖ * ‖(X : D)‖
    exact norm_smul_le c (X : D)

theorem unitary_skew_difference_injective {U V : D}
    (hU : U ∈ unitary D) (hV : V ∈ unitary D)
    (hnear : ‖U - 1‖ + ‖V - 1‖ < 2)
    (hpart : U - star U = V - star V) : U = V := by
  let E := U - V
  have hE : star E = E := by
    dsimp [E]
    rw [star_sub]
    rw [sub_eq_sub_iff_add_eq_add] at hpart ⊢
    simpa only [add_comm] using hpart.symm
  have hb : E * (U - 1) + (star V - 1) * E = -(2 : ℝ) • E := by
    calc
      E * (U - 1) + (star V - 1) * E =
          star E * U + star V * E - (E + E) := by rw [hE]; noncomm_ring
      _ = star U * U - star V * V - (E + E) := by
        dsimp [E]
        rw [star_sub]
        noncomm_ring
      _ = -(2 : ℝ) • E := by
        rw [(Unitary.mem_iff.mp hU).1, (Unitary.mem_iff.mp hV).1]
        simp [two_smul]
  have hVs : ‖star V - 1‖ = ‖V - 1‖ := by
    simpa only [star_sub, star_one] using norm_star (V - 1)
  have hn : 2 * ‖E‖ ≤ ‖E‖ * ‖U - 1‖ + ‖V - 1‖ * ‖E‖ := by
    calc
      2 * ‖E‖ = ‖-(2 : ℝ) • E‖ := by simp [norm_smul]
      _ = ‖E * (U - 1) + (star V - 1) * E‖ := congrArg norm hb.symm
      _ ≤ ‖E * (U - 1)‖ + ‖(star V - 1) * E‖ := norm_add_le _ _
      _ ≤ ‖E‖ * ‖U - 1‖ + ‖V - 1‖ * ‖E‖ := by
        exact add_le_add (norm_mul_le _ _) (by simpa only [hVs] using norm_mul_le (star V - 1) E)
  have hz : ‖E‖ = 0 := by nlinarith [norm_nonneg E]
  exact sub_eq_zero.mp (norm_eq_zero.mp hz)

theorem unitary_skewPart_injective {U V : D}
    (hU : U ∈ unitary D) (hV : V ∈ unitary D)
    (hnearU : ‖U - 1‖ < 1) (hnearV : ‖V - 1‖ < 1)
    (hpart : skewAdjointPart ℝ U = skewAdjointPart ℝ V) : U = V := by
  apply unitary_skew_difference_injective hU hV (by linarith)
  have he := congrArg (fun X : skewAdjoint D => (2 : ℝ) • (X : D)) hpart
  simpa only [skewAdjointPart_apply_coe, smul_smul, invOf_eq_inv,
    mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul] using he

variable [FiniteDimensional ℝ D]

def skewProjection : D →L[ℝ] (skewAdjoint.submodule ℝ D) :=
  (skewAdjointPart ℝ : D →ₗ[ℝ] (skewAdjoint.submodule ℝ D)).toContinuousLinearMap

theorem skewProjection_subtype :
    skewProjection.comp (skewAdjoint.submodule ℝ D).subtypeL =
      ContinuousLinearMap.id ℝ (skewAdjoint.submodule ℝ D) := by
  apply ContinuousLinearMap.ext
  intro X
  change skewAdjointPart ℝ (X : D) = X
  simpa only [LinearMap.comp_apply, LinearMap.id_apply, Submodule.subtype_apply] using
    congrArg (fun f : skewAdjoint D →ₗ[ℝ] skewAdjoint D => f X)
      (skewAdjointPart_comp_subtype_skewAdjoint ℝ (A := D))

end RecognitionPhysics.Derivation.Quantum.CubeUnitarySkewChart
