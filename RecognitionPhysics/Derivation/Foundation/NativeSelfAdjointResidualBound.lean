import RecognitionPhysics.Derivation.Foundation.NativeSelfAdjointFlowGenerator
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section
namespace RecognitionPhysics.Derivation.Foundation.NativeSelfAdjointResidualBound
open NativeSelfAdjointFlowGroup NativeSelfAdjointFlowGenerator
open scoped Topology
set_option maxHeartbeats 2400000
set_option maxRecDepth 8000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def phase (ω t : ℝ) : ℂ := Complex.exp (((ω*t : ℝ) : ℂ)*Complex.I)

theorem phase_norm (ω t : ℝ) : ‖phase ω t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem phase_zero (ω : ℝ) : phase ω 0 = 1 := by simp [phase]

theorem phase_neg_mul (ω t : ℝ) : phase (-ω) t * phase ω t = 1 := by
  rw [phase, phase, ← Complex.exp_add]
  simp only [neg_mul, Complex.ofReal_neg, neg_add_cancel, Complex.exp_zero]

theorem phase_derivative (ω t : ℝ) :
    HasDerivAt (phase ω) ((ω : ℂ)*Complex.I*phase ω t) t := by
  change HasDerivAt (fun y : ℝ => Complex.exp (((ω*y : ℝ) : ℂ)*Complex.I))
    ((ω : ℂ)*Complex.I*Complex.exp (((ω*t : ℝ) : ℂ)*Complex.I)) t
  have h := (Complex.hasDerivAt_exp ((ω : ℂ)*(t : ℂ)*Complex.I)).comp t
    ((Complex.ofRealCLM.hasDerivAt.const_mul (ω : ℂ)).mul_const Complex.I)
  change HasDerivAt (fun y : ℝ => Complex.exp ((ω : ℂ)*(y : ℂ)*Complex.I))
    (Complex.exp ((ω : ℂ)*(t : ℂ)*Complex.I) * ((ω : ℂ)*1*Complex.I)) t at h
  simpa only [phase, Complex.ofReal_mul, mul_one, mul_comm, mul_left_comm, mul_assoc] using h

theorem twisted_derivative (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (x : A.domain) (ω s : ℝ) :
    HasDerivAt (fun t => phase (-ω) t • unitaryFlow A hA t (x : E))
      (Complex.I • (phase (-ω) s • unitaryFlow A hA s (A x - (ω : ℂ) • (x : E)))) s := by
  convert (phase_derivative (-ω) s).smul (unitaryFlow_derivative A hA s x) using 1
  simp only [map_sub, map_smul, smul_sub, smul_smul, Complex.ofReal_neg]
  module

theorem residual_bound (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (x : A.domain) (ω t : ℝ) :
    ‖unitaryFlow A hA t (x : E) - phase ω t • (x : E)‖ ≤
      |t| * ‖A x - (ω : ℂ) • (x : E)‖ := by
  have hb (s : ℝ) :
      ‖Complex.I • (phase (-ω) s • unitaryFlow A hA s
        (A x - (ω : ℂ) • (x : E)))‖ ≤ ‖A x - (ω : ℂ) • (x : E)‖ := by
    rw [norm_smul, norm_smul, Complex.norm_I, phase_norm, one_mul, one_mul,
      (unitaryFlow A hA s).norm_map]
  have he := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s (_ : s ∈ (Set.univ : Set ℝ)) => (twisted_derivative A hA x ω s).hasDerivWithinAt)
    (fun s (_ : s ∈ (Set.univ : Set ℝ)) => hb s)
    (convex_univ : Convex ℝ (Set.univ : Set ℝ))
    (Set.mem_univ (0 : ℝ)) (Set.mem_univ t)
  have hn : ‖unitaryFlow A hA t (x : E) - phase ω t • (x : E)‖ =
      ‖phase (-ω) t • unitaryFlow A hA t (x : E) - (x : E)‖ := by
    have hm := norm_smul (phase (-ω) t)
      (unitaryFlow A hA t (x : E) - phase ω t • (x : E))
    rw [phase_norm, one_mul, smul_sub, smul_smul, phase_neg_mul, one_smul] at hm
    exact hm.symm
  rw [hn]
  simpa only [unitaryFlow_zero, phase_zero, one_smul, sub_zero, Real.norm_eq_abs,
    mul_comm] using he

end RecognitionPhysics.Derivation.Foundation.NativeSelfAdjointResidualBound
