import RecognitionPhysics.Derivation.Foundation.NativeSelfAdjointFlowGenerator
import RecognitionPhysics.Derivation.Foundation.NativeSelfAdjointFlowDomain
import RecognitionPhysics.Derivation.Foundation.NativePhotonCoupledOperator
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.SesquilinearForm.Basic

noncomputable section
namespace RecognitionPhysics.Derivation.Foundation.NativeSelfAdjointFirstMomentDisplacement

open NativePhotonCoupledOperator NativeSelfAdjointFlowGroup
open NativeSelfAdjointFlowGenerator NativeSelfAdjointFlowDomain
open scoped InnerProductSpace Topology
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 200000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
local instance : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E

def positiveEnergyForm (A : E →ₗ.[ℂ] E) : LinearMap.BilinForm ℝ A.domain :=
  (innerₗ E).compl₁₂ (A.domain.subtype.restrictScalars ℝ) (A.toFun.restrictScalars ℝ)

theorem positiveEnergyForm_apply (A : E →ₗ.[ℂ] E) (x y : A.domain) :
    positiveEnergyForm A x y = (inner ℂ (x : E) (A y)).re := rfl

theorem positiveEnergyForm_isSymm (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A) :
    (positiveEnergyForm A).IsSymm := by
  refine ⟨fun x y => ?_⟩
  change (inner ℂ (x : E) (A y)).re = (inner ℂ (y : E) (A x)).re
  rw [← selfAdjoint_formal A hA x y]
  exact inner_re_symm (𝕜 := ℂ) (A x) (y : E)

theorem positiveEnergyForm_I_smul (A : E →ₗ.[ℂ] E) (x : A.domain) :
    positiveEnergyForm A (Complex.I • x) (Complex.I • x) =
      positiveEnergyForm A x x := by
  simp only [positiveEnergyForm_apply, Submodule.coe_smul, A.map_smul,
    inner_smul_left, inner_smul_right]
  simp [← mul_assoc]

theorem positiveEnergyForm_flow_conserved (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (t : ℝ) (x : A.domain) :
    positiveEnergyForm A
      ⟨unitaryFlow A hA t (x : E), unitaryFlow_mem_domain A hA t x⟩
      ⟨unitaryFlow A hA t (x : E), unitaryFlow_mem_domain A hA t x⟩ =
      positiveEnergyForm A x x := by
  rw [positiveEnergyForm_apply, unitaryFlow_generator_commute,
    LinearIsometryEquiv.inner_map_map, positiveEnergyForm_apply]

def correlation (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A) (x : A.domain) (t : ℝ) : ℝ :=
  (inner ℂ (x : E) (unitaryFlow A hA t (x : E))).re

theorem correlation_derivative (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (x : A.domain) (t : ℝ) :
    HasDerivAt (correlation A hA x)
      (positiveEnergyForm A x
        (Complex.I • ⟨unitaryFlow A hA t (x : E), unitaryFlow_mem_domain A hA t x⟩)) t := by
  have hd := (hasDerivAt_const t (x : E)).inner ℝ (unitaryFlow_derivative A hA t x)
  rw [← unitaryFlow_generator_commute A hA t x] at hd
  simpa only [correlation, positiveEnergyForm_apply, Submodule.coe_smul,
    A.map_smul, real_inner_eq_re_inner ℂ, inner_zero_left, map_zero, add_zero,
    RCLike.re_to_complex] using hd

theorem correlation_derivative_norm_le (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hpos : ∀ y : A.domain, 0 ≤ (inner ℂ (y : E) (A y)).re)
    (x : A.domain) (t : ℝ) :
    ‖positiveEnergyForm A x
      (Complex.I • ⟨unitaryFlow A hA t (x : E), unitaryFlow_mem_domain A hA t x⟩)‖ ≤
      positiveEnergyForm A x x := by
  let y : A.domain :=
    ⟨unitaryFlow A hA t (x : E), unitaryFlow_mem_domain A hA t x⟩
  have hb := (positiveEnergyForm A).apply_sq_le_of_symm
    (fun u => hpos u)
    (LinearMap.BilinForm.isSymm_iff.mp (positiveEnergyForm_isSymm A hA)) x (Complex.I • y)
  rw [positiveEnergyForm_I_smul, positiveEnergyForm_flow_conserved A hA t x] at hb
  have hp : 0 ≤ positiveEnergyForm A x x := hpos x
  rw [Real.norm_eq_abs]
  have hs : |positiveEnergyForm A x (Complex.I • y)| ^ 2 =
      positiveEnergyForm A x (Complex.I • y) ^ 2 := sq_abs _
  change |positiveEnergyForm A x (Complex.I • y)| ≤ _
  nlinarith [abs_nonneg (positiveEnergyForm A x (Complex.I • y))]

theorem correlation_displacement_le (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hpos : ∀ y : A.domain, 0 ≤ (inner ℂ (y : E) (A y)).re)
    (x : A.domain) (t : ℝ) :
    |correlation A hA x t - correlation A hA x 0| ≤
      |t| * positiveEnergyForm A x x := by
  have hb := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s (_ : s ∈ Set.univ) => (correlation_derivative A hA x s).hasDerivWithinAt)
    (fun s _ => correlation_derivative_norm_le A hA hpos x s)
    (convex_univ : Convex ℝ (Set.univ : Set ℝ)) (Set.mem_univ 0) (Set.mem_univ t)
  simpa only [Real.norm_eq_abs, sub_zero, mul_comm] using hb

theorem flow_displacement_sq_le (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hpos : ∀ y : A.domain, 0 ≤ (inner ℂ (y : E) (A y)).re)
    (x : A.domain) (t : ℝ) :
    ‖unitaryFlow A hA t (x : E) - (x : E)‖ ^ 2 ≤
      2 * |t| * (inner ℂ (x : E) (A x)).re := by
  have hs : ‖unitaryFlow A hA t (x : E) - (x : E)‖ ^ 2 =
      2 * (correlation A hA x 0 - correlation A hA x t) := by
    rw [norm_sub_sq (𝕜 := ℂ), LinearIsometryEquiv.norm_map,
      inner_re_symm (𝕜 := ℂ) (unitaryFlow A hA t (x : E)) (x : E)]
    simp only [correlation, unitaryFlow_zero, ← RCLike.re_to_complex,
      inner_self_eq_norm_sq (𝕜 := ℂ)]
    ring
  have hb := (abs_le.mp (correlation_displacement_le A hA hpos x t)).1
  rw [hs, ← positiveEnergyForm_apply]
  linarith

theorem flow_displacement_le (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hpos : ∀ y : A.domain, 0 ≤ (inner ℂ (y : E) (A y)).re)
    (x : A.domain) (t : ℝ) :
    ‖unitaryFlow A hA t (x : E) - (x : E)‖ ≤
      Real.sqrt (2 * |t| * (inner ℂ (x : E) (A x)).re) := by
  have hp : 0 ≤ 2 * |t| * (inner ℂ (x : E) (A x)).re :=
    mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg t)) (hpos x)
  have hb := flow_displacement_sq_le A hA hpos x t
  nlinarith [Real.sq_sqrt hp, Real.sqrt_nonneg (2 * |t| * (inner ℂ (x : E) (A x)).re),
    norm_nonneg (unitaryFlow A hA t (x : E) - (x : E))]

end RecognitionPhysics.Derivation.Foundation.NativeSelfAdjointFirstMomentDisplacement
