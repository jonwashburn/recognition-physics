import RecognitionPhysics.Derivation.Foundation.NativeSelfAdjointFlowDomain
import RecognitionPhysics.Derivation.Foundation.NativeSelfAdjointQuadraticBound

noncomputable section
namespace RecognitionPhysics.Derivation.Foundation.NativeSelfAdjointEnergyDistance
open NativeSelfAdjointFlowGroup NativeSelfAdjointFlowDomain
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem energy_distance_bound (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (x y : A.domain) (t : ℝ) :
    |(inner ℂ (y : E) (A y)).re - (inner ℂ (x : E) (A x)).re| ≤
      (‖A y‖ + ‖A x‖) * ‖unitaryFlow A hA t (x : E) - (y : E)‖ := by
  let u : A.domain := ⟨unitaryFlow A hA t (x : E), unitaryFlow_mem_domain A hA t x⟩
  have hn : ‖A u‖ = ‖A x‖ :=
    (congrArg norm (unitaryFlow_generator_commute A hA t x)).trans
      ((unitaryFlow A hA t).norm_map (A x))
  have he : (inner ℂ (u : E) (A u)).re = (inner ℂ (x : E) (A x)).re := by
    calc
      _ = (inner ℂ (u : E) (unitaryFlow A hA t (A x))).re :=
        congrArg (fun z => (inner ℂ (u : E) z).re)
          (unitaryFlow_generator_commute A hA t x)
      _ = _ := congrArg Complex.re
        ((unitaryFlow A hA t).inner_map_map (x : E) (A x))
  have hb := NativeOriginalSourcePreparationPulseErrorFloor.quadratic_difference_bound A hA y u
  rw [he, hn] at hb
  simpa only [u, norm_sub_rev] using hb
end RecognitionPhysics.Derivation.Foundation.NativeSelfAdjointEnergyDistance
