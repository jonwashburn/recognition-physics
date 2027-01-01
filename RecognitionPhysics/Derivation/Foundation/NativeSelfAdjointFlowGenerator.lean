import RecognitionPhysics.Derivation.Foundation.NativeSelfAdjointFlowContinuity
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
# Differentiating the unitary flow

The derivative statement applies to vectors in the operator domain.
The proof passes to the limit through regularized operators.
-/

noncomputable section
namespace RecognitionPhysics.Derivation.Foundation.NativeSelfAdjointFlowGenerator

open Filter RecognitionPhysics.Foundation.NativeSelfAdjointResolvent NativeSelfAdjointRegularization
open NativeSelfAdjointFlowLimit NativeSelfAdjointFlowGroup NativeSelfAdjointFlowContinuity
open NativeBoundedHamiltonianFlow NativeBoundedFlowComparison
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem approximateFlow_derivative (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (n : ℕ) (t : ℝ) (x : E) :
    HasDerivAt (fun s => approximateFlow A hA n s x)
      (Complex.I • approximateFlow A hA n t (approximation A hA n x)) t := by
  have h := orbit_derivative (approximation A hA n)
    (regularized_isSelfAdjoint A hA _ _) t x
  have hc := congrArg (fun T : E →L[ℂ] E => T x)
    (commute_evolution_right (approximation A hA n) _ (Commute.refl _) t).eq
  change approximation A hA n (evolution (approximation A hA n) t x) =
    evolution (approximation A hA n) t (approximation A hA n x) at hc
  simpa only [approximateFlow, unitaryEvolution_apply, hc] using h

theorem approximateFlow_derivative_uniform (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (T : ℝ) (hT : 0 ≤ T) (x : A.domain) :
    TendstoUniformlyOn
      (fun n t => Complex.I • approximateFlow A hA n t (approximation A hA n (x : E)))
      (fun t => Complex.I • unitaryFlow A hA t (A x)) atTop {t | |t| ≤ T} := by
  apply Metric.tendstoUniformlyOn_iff.2
  intro ε hε
  have hδ : 0 < ε / 2 := by positivity
  filter_upwards [Metric.tendsto_nhds.1 (approximation_tendsto A hA x) (ε / 2) hδ,
    Metric.tendstoUniformlyOn_iff.1 (approximateFlow_uniform A hA T hT (A x))
      (ε / 2) hδ] with n hn hm
  intro t ht
  rw [dist_eq_norm, ← smul_sub, norm_smul, Complex.norm_I, one_mul, ← dist_eq_norm]
  have hd := dist_triangle (unitaryFlow A hA t (A x))
    (approximateFlow A hA n t (A x))
    (approximateFlow A hA n t (approximation A hA n (x : E)))
  rw [(approximateFlow A hA n t).isometry.dist_eq, dist_comm (A x)] at hd
  have hh := hm t ht
  linarith

theorem unitaryFlow_derivative (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (t : ℝ) (x : A.domain) :
    HasDerivAt (fun s => unitaryFlow A hA s (x : E))
      (Complex.I • unitaryFlow A hA t (A x)) t := by
  have hs : IsOpen {s : ℝ | |s| < |t| + 1} := isOpen_lt continuous_abs continuous_const
  have hsub : {s : ℝ | |s| < |t| + 1} ⊆ {s : ℝ | |s| ≤ |t| + 1} := by
    intro s h
    change |s| ≤ |t| + 1
    change |s| < |t| + 1 at h
    exact h.le
  apply hasDerivAt_of_tendstoUniformlyOn hs
    ((approximateFlow_derivative_uniform A hA (|t| + 1) (by positivity) x).mono hsub)
    (Eventually.of_forall fun n s _ => approximateFlow_derivative A hA n s (x : E))
    (fun s _ => unitaryFlow_tendsto A hA s (x : E))
  change |t| < |t| + 1
  linarith

end RecognitionPhysics.Derivation.Foundation.NativeSelfAdjointFlowGenerator
