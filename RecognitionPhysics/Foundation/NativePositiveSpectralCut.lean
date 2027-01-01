import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.SpecialFunctions.PosPart
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

noncomputable section
namespace RecognitionPhysics.Foundation.NativePositiveSpectralCut

open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
local notation "Op" => E →L[ℂ] E
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

def lowSpace (P : Op) (a : ℝ) : Submodule ℂ E :=
  LinearMap.ker ((P - a • (1 : Op))⁺ : Op).toLinearMap

instance completeSpace_lowSpace (P : Op) (a : ℝ) : CompleteSpace (lowSpace P a) := by
  exact ContinuousLinearMap.completeSpace_ker ((P - a • (1 : Op))⁺ : Op)

def lowCut (P : Op) (a : ℝ) : Op := (lowSpace P a).starProjection

def highCut (P : Op) (a : ℝ) : Op := 1 - lowCut P a

theorem decomposition (P : Op) (a : ℝ) (hP : IsSelfAdjoint P) :
    P = a • (1 : Op) + (P - a • (1 : Op))⁺ - (P - a • (1 : Op))⁻ := by
  have h := CFC.posPart_sub_negPart (P - a • (1 : Op))
    (hP.sub ((IsSelfAdjoint.all a).smul (IsSelfAdjoint.one Op)))
  calc
    P = (P - a • (1 : Op)) + a • (1 : Op) := (sub_add_cancel _ _).symm
    _ = ((P - a • (1 : Op))⁺ - (P - a • (1 : Op))⁻) + a • (1 : Op) :=
      congrArg (fun T : Op => T + a • (1 : Op)) h.symm
    _ = a • (1 : Op) + (P - a • (1 : Op))⁺ - (P - a • (1 : Op))⁻ := by abel

theorem posPart_commutes (P : Op) (a : ℝ) (hP : IsSelfAdjoint P) :
    (P - a • (1 : Op))⁺ * P = P * (P - a • (1 : Op))⁺ := by
  let B : Op := (P - a • (1 : Op))⁺
  let C : Op := (P - a • (1 : Op))⁻
  have hb : B * C = 0 := CFC.posPart_mul_negPart _
  have hc : C * B = 0 := CFC.negPart_mul_posPart _
  have hd : P = a • (1 : Op) + B - C := decomposition P a hP
  change B * P = P * B
  rw [hd]
  simp only [mul_sub, mul_add, sub_mul, add_mul, mul_smul_comm,
    smul_mul_assoc, mul_one, one_mul, hb, hc, sub_zero]

theorem low_invariant (P : Op) (a : ℝ) (hP : IsSelfAdjoint P)
    {x : E} (hx : x ∈ lowSpace P a) : P x ∈ lowSpace P a := by
  change (P - a • (1 : Op))⁺ x = 0 at hx
  change (P - a • (1 : Op))⁺ (P x) = 0
  have h := congrArg (fun T : Op => T x) (posPart_commutes P a hP)
  simpa only [ContinuousLinearMap.mul_apply, hx, map_zero] using h

theorem high_invariant (P : Op) (a : ℝ) (hP : IsSelfAdjoint P)
    {x : E} (hx : x ∈ (lowSpace P a)ᗮ) : P x ∈ (lowSpace P a)ᗮ := by
  intro w hw
  calc
    inner ℂ w (P x) = inner ℂ (P w) x := (hP.isSymmetric w x).symm
    _ = 0 := hx (P w) (low_invariant P a hP hw)

theorem lowCut_mem (P : Op) (a : ℝ) (x : E) : lowCut P a x ∈ lowSpace P a :=
  (lowSpace P a).starProjection_apply_mem x

theorem highCut_mem (P : Op) (a : ℝ) (x : E) : highCut P a x ∈ (lowSpace P a)ᗮ := by
  exact (lowSpace P a).sub_starProjection_mem_orthogonal x

theorem lowCut_commutes (P : Op) (a : ℝ) (hP : IsSelfAdjoint P) :
    lowCut P a * P = P * lowCut P a := by
  ext x
  change (lowSpace P a).starProjection (P x) = P ((lowSpace P a).starProjection x)
  apply (lowSpace P a).eq_starProjection_of_mem_orthogonal
    (low_invariant P a hP ((lowSpace P a).starProjection_apply_mem x))
  simpa only [map_sub] using
    high_invariant P a hP ((lowSpace P a).sub_starProjection_mem_orthogonal x)

theorem highCut_commutes (P : Op) (a : ℝ) (hP : IsSelfAdjoint P) :
    highCut P a * P = P * highCut P a := by
  simp only [highCut, sub_mul, mul_sub, one_mul, mul_one, lowCut_commutes P a hP]

theorem lowCut_selfAdjoint (P : Op) (a : ℝ) : IsSelfAdjoint (lowCut P a) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    (lowSpace P a).starProjection_isSymmetric

theorem highCut_selfAdjoint (P : Op) (a : ℝ) : IsSelfAdjoint (highCut P a) :=
  (IsSelfAdjoint.one Op).sub (lowCut_selfAdjoint P a)

theorem lowCut_idempotent (P : Op) (a : ℝ) : lowCut P a * lowCut P a = lowCut P a :=
  (lowSpace P a).isIdempotentElem_starProjection

theorem highCut_eq_orthogonal (P : Op) (a : ℝ) :
    highCut P a = (lowSpace P a)ᗮ.starProjection :=
  (lowSpace P a).starProjection_orthogonal.symm

theorem lowCut_norm_le (P : Op) (a : ℝ) : ‖lowCut P a‖ ≤ 1 :=
  (lowSpace P a).starProjection_norm_le

theorem highCut_norm_le (P : Op) (a : ℝ) : ‖highCut P a‖ ≤ 1 := by
  rw [highCut_eq_orthogonal]
  exact (lowSpace P a)ᗮ.starProjection_norm_le

theorem low_formula (P : Op) (a : ℝ) (hP : IsSelfAdjoint P)
    {x : E} (hx : x ∈ lowSpace P a) :
    P x = a • x - (P - a • (1 : Op))⁻ x := by
  change (P - a • (1 : Op))⁺ x = 0 at hx
  have h := congrArg (fun T : Op => T x) (decomposition P a hP)
  simpa only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, hx, add_zero] using h

theorem negPart_high_eq_zero (P : Op) (a : ℝ)
    {x : E} (hx : x ∈ (lowSpace P a)ᗮ) : (P - a • (1 : Op))⁻ x = 0 := by
  let B : Op := (P - a • (1 : Op))⁺
  let C : Op := (P - a • (1 : Op))⁻
  have hC : IsSelfAdjoint C := (CFC.negPart_nonneg _).isSelfAdjoint
  have hmem : C (C x) ∈ lowSpace P a := by
    change (B * C) (C x) = 0
    rw [show B * C = 0 from CFC.posPart_mul_negPart _]
    rfl
  change C x = 0
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  calc
    inner ℂ (C x) (C x) = inner ℂ x (C (C x)) := hC.isSymmetric x (C x)
    _ = 0 := ((lowSpace P a).mem_orthogonal' x).mp hx (C (C x)) hmem

theorem high_formula (P : Op) (a : ℝ) (hP : IsSelfAdjoint P)
    {x : E} (hx : x ∈ (lowSpace P a)ᗮ) :
    P x = a • x + (P - a • (1 : Op))⁺ x := by
  have h := congrArg (fun T : Op => T x) (decomposition P a hP)
  simpa only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply,
    negPart_high_eq_zero P a hx, sub_zero] using h

theorem low_quadratic_le (P : Op) (a : ℝ) (hP : IsSelfAdjoint P)
    {x : E} (hx : x ∈ lowSpace P a) :
    (inner ℂ (P x) x).re ≤ a * ‖x‖ ^ 2 := by
  have hn := ((ContinuousLinearMap.nonneg_iff_isPositive _).mp
    (CFC.negPart_nonneg (P - a • (1 : Op)))).re_inner_nonneg_left x
  change 0 ≤ (inner ℂ ((P - a • (1 : Op))⁻ x) x).re at hn
  have hself : (inner ℂ x x).re = ‖x‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) x).symm
  rw [low_formula P a hP hx]
  simp only [inner_sub_left, inner_smul_left_eq_smul, Complex.sub_re,
    Complex.smul_re, smul_eq_mul, hself]
  linarith

theorem high_quadratic_le (P : Op) (a : ℝ) (hP : IsSelfAdjoint P)
    {x : E} (hx : x ∈ (lowSpace P a)ᗮ) :
    a * ‖x‖ ^ 2 ≤ (inner ℂ (P x) x).re := by
  have hn := ((ContinuousLinearMap.nonneg_iff_isPositive _).mp
    (CFC.posPart_nonneg (P - a • (1 : Op)))).re_inner_nonneg_left x
  change 0 ≤ (inner ℂ ((P - a • (1 : Op))⁺ x) x).re at hn
  have hself : (inner ℂ x x).re = ‖x‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) x).symm
  rw [high_formula P a hP hx]
  simp only [inner_add_left, inner_smul_left_eq_smul, Complex.add_re,
    Complex.smul_re, smul_eq_mul, hself]
  linarith

theorem cut_quadratic_bounds (P : Op) (a : ℝ) (hP : IsSelfAdjoint P) (x : E) :
    (inner ℂ (P (lowCut P a x)) (lowCut P a x)).re ≤ a * ‖lowCut P a x‖ ^ 2 ∧
    a * ‖highCut P a x‖ ^ 2 ≤ (inner ℂ (P (highCut P a x)) (highCut P a x)).re :=
  ⟨low_quadratic_le P a hP (lowCut_mem P a x),
    high_quadratic_le P a hP (highCut_mem P a x)⟩

end RecognitionPhysics.Foundation.NativePositiveSpectralCut
