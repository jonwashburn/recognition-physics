import RecognitionPhysics.Derivation.Foundation.NativeSelfAdjointEnergyDistance

noncomputable section
namespace RecognitionPhysics.Derivation.Foundation.NativeSelfAdjointWorkBound
open NativeSelfAdjointFlowGroup
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def WorkBound (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (x y : A.domain) (W : ℝ) : Prop :=
  ∀ t : ℝ, |W| ≤ (‖A y‖ + ‖A x‖) *
    ‖unitaryFlow A hA (-t) (x : E) - (y : E)‖

theorem of_energy_difference (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (x y : A.domain) (W : ℝ)
    (hW : W = (inner ℂ (y : E) (A y)).re - (inner ℂ (x : E) (A x)).re) :
    WorkBound A hA x y W := by
  intro t
  rw [hW]
  exact NativeSelfAdjointEnergyDistance.energy_distance_bound A hA x y (-t)

theorem exact_endpoint (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (x y : A.domain) (W t : ℝ) (h : WorkBound A hA x y W)
    (hend : unitaryFlow A hA (-t) (x : E) = (y : E)) : W = 0 := by
  have hb := h t
  rw [hend, sub_self, norm_zero, mul_zero] at hb
  exact abs_eq_zero.mp (le_antisymm hb (abs_nonneg _))
end RecognitionPhysics.Derivation.Foundation.NativeSelfAdjointWorkBound
