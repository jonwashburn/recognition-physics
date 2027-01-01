import RecognitionPhysics.Derivation.Foundation.NativeSelfAdjointFlowGenerator
import Mathlib.Analysis.InnerProductSpace.Calculus

noncomputable section
namespace RecognitionPhysics.Derivation.Foundation.NativeSelfAdjointFlowDomainConverse
open NativeSelfAdjointFlowGroup NativeSelfAdjointFlowGenerator
open scoped InnerProductSpace
variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
set_option maxHeartbeats 600000

theorem value_of_flow_derivative (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (x z : E) (hd : HasDerivAt (fun t : ℝ => unitaryFlow A hA t x) z 0) :
    ∃ hx : x ∈ A.domain, A ⟨x, hx⟩ = -Complex.I • z := by
  apply RecognitionPhysics.Foundation.NativeSelfAdjointResolvent.value_of_pairing A hA x (-Complex.I • z)
  intro y
  have hy : HasDerivAt (fun t : ℝ => unitaryFlow A hA t (y : E))
      (Complex.I • A y) 0 := by
    simpa only [unitaryFlow_zero] using unitaryFlow_derivative A hA 0 y
  have hp := hd.inner ℂ hy
  have hc : HasDerivAt (fun t : ℝ =>
      inner ℂ (unitaryFlow A hA t x) (unitaryFlow A hA t (y : E))) 0 0 := by
    convert hasDerivAt_const (0 : ℝ) (inner ℂ x (y : E)) using 1
    funext t
    exact (unitaryFlow A hA t).inner_map_map x (y : E)
  have he := hp.unique hc
  simp only [unitaryFlow_zero, inner_smul_right] at he
  have hm := congrArg (fun c : ℂ => Complex.I * c) he
  change Complex.I * (Complex.I * inner ℂ x (A y) + inner ℂ z (y : E)) = Complex.I * 0 at hm
  rw [mul_add, ← mul_assoc, Complex.I_mul_I, neg_one_mul, mul_zero] at hm
  rw [inner_smul_left, map_neg, Complex.conj_I, neg_neg]
  linear_combination hm

theorem differentiableAt_zero_iff_mem_domain (A : E →ₗ.[ℂ] E)
    (hA : IsSelfAdjoint A) (x : E) :
    DifferentiableAt ℝ (fun t : ℝ => unitaryFlow A hA t x) 0 ↔ x ∈ A.domain := by
  constructor
  · intro hd
    exact (value_of_flow_derivative A hA x _ hd.hasDerivAt).choose
  · intro hx
    exact (unitaryFlow_derivative A hA 0 ⟨x, hx⟩).differentiableAt

theorem generator_intertwining_of_flow (A : E →ₗ.[ℂ] E) (B : F →ₗ.[ℂ] F)
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (V : F →L[ℂ] E)
    (hf : ∀ (t : ℝ) (x : F), unitaryFlow A hA t (V x) = V (unitaryFlow B hB t x)) :
    ∃ hdom : ∀ x : B.domain, V (x : F) ∈ A.domain,
      ∀ x : B.domain, A ⟨V (x : F), hdom x⟩ = V (B x) := by
  have hv (x : B.domain) : HasDerivAt
      (fun t : ℝ => unitaryFlow A hA t (V (x : F))) (Complex.I • V (B x)) 0 := by
    have hd := (V.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
      (unitaryFlow_derivative B hB 0 x)
    change HasDerivAt (fun t : ℝ => V (unitaryFlow B hB t (x : F)))
      (V (Complex.I • unitaryFlow B hB 0 (B x))) 0 at hd
    simpa only [unitaryFlow_zero, map_smul, hf] using hd
  have hh (x : B.domain) := value_of_flow_derivative A hA (V (x : F))
    (Complex.I • V (B x)) (hv x)
  refine ⟨fun x => (hh x).choose, fun x => ?_⟩
  simpa only [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
    using (hh x).choose_spec

end RecognitionPhysics.Derivation.Foundation.NativeSelfAdjointFlowDomainConverse
