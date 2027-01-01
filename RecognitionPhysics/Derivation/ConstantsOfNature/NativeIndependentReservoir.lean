import RecognitionPhysics.Derivation.Foundation.NativePhotonCoupledOperator
import RecognitionPhysics.Derivation.Foundation.NativeSelfAdjointFlowDomain

noncomputable section
namespace RecognitionPhysics.Derivation.Constants.AlphaGenesis.NativeIndependentReservoir
open RecognitionPhysics.Derivation.Foundation
open NativePhotonCoupledOperator NativeSelfAdjointFlowGroup
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

abbrev Space (E : Type*) [NormedAddCommGroup E] := PiLp 2 (fun _ : Bool => E)

def port (b : Bool) : Space E →L[ℂ] E := PiLp.proj (𝕜 := ℂ) 2 (fun _ : Bool => E) b

def transfer (B : E →L[ℂ] E) : Space E →L[ℂ] Space E :=
  (port false).adjoint.comp (B.comp (port true))

def reservoir (omega : ℝ) : Space E →L[ℂ] Space E :=
  (omega : ℂ) • ((port true).adjoint.comp (port true))

def interaction (strength : ℝ) (B : E →L[ℂ] E) : Space E →L[ℂ] Space E :=
  (strength : ℂ) • (transfer B + (transfer B).adjoint)

def sourceLift (A : E →ₗ.[ℂ] E) := productOperator (fun _ : Bool => A)

def total (A : E →ₗ.[ℂ] E) (omega strength : ℝ) (B : E →L[ℂ] E) :=
  boundedPerturb (sourceLift A) (reservoir omega + interaction strength B)

theorem total_domain (A : E →ₗ.[ℂ] E) (omega strength : ℝ) (B : E →L[ℂ] E) :
    (total A omega strength B).domain = productDomain (fun _ : Bool => A) := rfl

theorem reservoir_symmetric (omega : ℝ) (x y : Space E) :
    inner ℂ (reservoir omega x) y = inner ℂ x (reservoir omega y) := by
  simp only [reservoir, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]

theorem interaction_symmetric (strength : ℝ) (B : E →L[ℂ] E) (x y : Space E) :
    inner ℂ (interaction strength B x) y = inner ℂ x (interaction strength B y) := by
  simp only [interaction, ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
    inner_smul_left, inner_smul_right, Complex.conj_ofReal, inner_add_left,
    inner_add_right, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_right]
  ring

theorem total_selfAdjoint (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (omega strength : ℝ) (B : E →L[ℂ] E) : IsSelfAdjoint (total A omega strength B) := by
  apply boundedPerturb_isSelfAdjoint _
    (productOperator_isSelfAdjoint _ (fun _ => hA))
  intro x y
  simp only [ContinuousLinearMap.add_apply, inner_add_left, inner_add_right,
    reservoir_symmetric, interaction_symmetric]

def reservoirEnergy (omega : ℝ) (x : Space E) : ℝ :=
  (inner ℂ x (reservoir omega x)).re

def interactionEnergy (strength : ℝ) (B : E →L[ℂ] E) (x : Space E) : ℝ :=
  (inner ℂ x (interaction strength B x)).re

theorem reservoirEnergy_formula (omega : ℝ) (x : Space E) :
    reservoirEnergy omega x = omega * ‖x true‖^2 := by
  simp only [reservoirEnergy, reservoir, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, inner_smul_right,
    ContinuousLinearMap.adjoint_inner_right,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hn : (inner ℂ (port true x) (port true x)).re = ‖port true x‖ ^ 2 :=
    (norm_sq_eq_re_inner (𝕜 := ℂ) (port true x)).symm
  rw [hn]
  rfl

theorem reservoirEnergy_nonneg (omega : ℝ) (h : 0 ≤ omega) (x : Space E) :
    0 ≤ reservoirEnergy omega x := by
  rw [reservoirEnergy_formula]
  exact mul_nonneg h (sq_nonneg _)

def prepare (x : E) : Space E := WithLp.toLp 2 (fun b => if b then x else 0)

def preparedDomain (A : E →ₗ.[ℂ] E) (x : A.domain) : (sourceLift A).domain :=
  ⟨prepare (x : E), by
    intro b
    cases b
    · exact A.domain.zero_mem
    · exact x.property⟩

theorem prepared_reservoirEnergy (omega : ℝ) (x : E) :
    reservoirEnergy omega (prepare x) = omega * ‖x‖^2 := by
  rw [reservoirEnergy_formula]
  rfl

theorem prepared_interactionEnergy (strength : ℝ) (B : E →L[ℂ] E) (x : E) :
    interactionEnergy strength B (prepare x) = 0 := by
  have hf : port false (prepare x) = 0 := rfl
  have ht : inner ℂ (prepare x) (transfer B (prepare x)) = 0 := by
    simp only [transfer, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_right, hf, inner_zero_left]
  have hs : inner ℂ (transfer B (prepare x)) (prepare x) = 0 := by
    rw [← inner_conj_symm, ht]
    exact map_zero (starRingEnd ℂ)
  simp only [interactionEnergy, interaction, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.add_apply, inner_smul_right, inner_add_right,
    ContinuousLinearMap.adjoint_inner_right, ht, hs, add_zero, mul_zero, Complex.zero_re]

def evolved (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (omega strength t : ℝ) (B : E →L[ℂ] E) (x : (sourceLift A).domain) :
    (sourceLift A).domain :=
  ⟨unitaryFlow (total A omega strength B) (total_selfAdjoint A hA omega strength B)
      t (x : Space E),
    NativeSelfAdjointFlowDomain.unitaryFlow_mem_domain _
      (total_selfAdjoint A hA omega strength B) t x⟩

theorem autonomous_debit (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (omega strength t : ℝ) (B : E →L[ℂ] E) (x : (sourceLift A).domain) :
    let y := evolved A hA omega strength t B x
    (inner ℂ (y : Space E) (sourceLift A y)).re -
        (inner ℂ (x : Space E) (sourceLift A x)).re =
      (reservoirEnergy omega (x : Space E) - reservoirEnergy omega (y : Space E)) +
      (interactionEnergy strength B (x : Space E) -
        interactionEnergy strength B (y : Space E)) := by
  dsimp only
  let G := total A omega strength B
  let hG := total_selfAdjoint A hA omega strength B
  let U := unitaryFlow G hG t
  have hc : G (evolved A hA omega strength t B x) = U (G x) :=
    NativeSelfAdjointFlowDomain.unitaryFlow_generator_commute G hG t x
  have he : (inner ℂ (evolved A hA omega strength t B x : Space E)
      (G (evolved A hA omega strength t B x))).re =
      (inner ℂ (x : Space E) (G x)).re := by
    rw [hc]
    change (inner ℂ (U (x : Space E)) (U (G x))).re =
      (inner ℂ (x : Space E) (G x)).re
    exact congrArg Complex.re (U.inner_map_map (x : Space E) (G x))
  change (inner ℂ (_ : Space E)
      (sourceLift A _ + (reservoir omega _ + interaction strength B _))).re =
    (inner ℂ (x : Space E)
      (sourceLift A x + (reservoir omega (x : Space E) +
        interaction strength B (x : Space E)))).re at he
  simp only [inner_add_right, Complex.add_re] at he
  change (inner ℂ (evolved A hA omega strength t B x : Space E)
      (sourceLift A (evolved A hA omega strength t B x))).re +
      (reservoirEnergy omega (evolved A hA omega strength t B x : Space E) +
        interactionEnergy strength B (evolved A hA omega strength t B x : Space E)) =
    (inner ℂ (x : Space E) (sourceLift A x)).re +
      (reservoirEnergy omega (x : Space E) + interactionEnergy strength B (x : Space E)) at he
  linarith

end RecognitionPhysics.Derivation.Constants.AlphaGenesis.NativeIndependentReservoir
