import RecognitionPhysics.Derivation.Foundation.NativeBoundedHamiltonianFlow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

noncomputable section
namespace RecognitionPhysics.Derivation.Foundation.NativeBoundedFlowComparison

open NativeBoundedHamiltonianFlow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem commute_evolution_right (B C : E →L[ℂ] E) (h : Commute B C) (t : ℝ) :
    Commute B (evolution C t) := by
  exact ((h.smul_right Complex.I).smul_right t).exp_right (𝕂 := ℝ)

omit [CompleteSpace E] in
theorem evolution_commute (B C : E →L[ℂ] E) (h : Commute B C) (s t : ℝ) :
    Commute (evolution B s) (evolution C t) := by
  exact (((h.smul_left Complex.I).smul_right Complex.I).smul_left s |>.smul_right t).exp
    (𝕂 := ℝ)

theorem evolution_sub (B C : E →L[ℂ] E) (h : Commute B C) (t : ℝ) :
    evolution (B - C) t = evolution B t * evolution C (-t) := by
  have he : t • generator (B - C) = t • generator B + (-t) • generator C := by
    simp only [generator, smul_add, smul_neg, neg_smul, sub_eq_add_neg]
  unfold evolution
  rw [he]
  exact NormedSpace.exp_add_of_commute
    ((((h.smul_left Complex.I).smul_right Complex.I).smul_left t).smul_right (-t))

theorem displacement_bound (B : E →L[ℂ] E) (hB : IsSelfAdjoint B)
    (t : ℝ) (x : E) : ‖unitaryEvolution B hB t x - x‖ ≤ |t| * ‖B x‖ := by
  have hb (s : ℝ) : ‖Complex.I • B (unitaryEvolution B hB s x)‖ ≤ ‖B x‖ := by
    have hc := congrArg (fun T : E →L[ℂ] E => T x)
      (commute_evolution_right B B (Commute.refl B) s).eq
    change B (evolution B s x) = evolution B s (B x) at hc
    rw [unitaryEvolution_apply, hc, norm_smul, Complex.norm_I, one_mul,
      evolution_norm B hB]
  have he := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s (_ : s ∈ (Set.univ : Set ℝ)) => (orbit_derivative B hB s x).hasDerivWithinAt)
    (fun s (_ : s ∈ (Set.univ : Set ℝ)) => hb s)
    (convex_univ : Convex ℝ (Set.univ : Set ℝ))
    (Set.mem_univ (0 : ℝ)) (Set.mem_univ t)
  simpa only [unitaryEvolution_zero, sub_zero, Real.norm_eq_abs, mul_comm] using he

theorem comparison_bound (B C : E →L[ℂ] E) (hB : IsSelfAdjoint B)
    (hC : IsSelfAdjoint C) (h : Commute B C) (t : ℝ) (x : E) :
    ‖unitaryEvolution B hB t x - unitaryEvolution C hC t x‖ ≤
      |t| * ‖(B - C) x‖ := by
  have hd := displacement_bound (B - C) (hB.sub hC) t x
  have he : evolution C t (evolution (B - C) t x) = evolution B t x := by
    rw [evolution_sub B C h]
    change (evolution C t * (evolution B t * evolution C (-t))) x = _
    rw [← mul_assoc, (evolution_commute C B h.symm t t).eq, mul_assoc,
      ← evolution_add, add_neg_cancel, evolution_zero, mul_one]
  have hn := evolution_norm C hC t (evolution (B - C) t x - x)
  rw [map_sub, he] at hn
  simpa only [unitaryEvolution_apply, ← hn] using hd

end RecognitionPhysics.Derivation.Foundation.NativeBoundedFlowComparison
