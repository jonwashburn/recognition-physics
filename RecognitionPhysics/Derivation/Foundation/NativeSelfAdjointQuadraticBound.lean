import RecognitionPhysics.Derivation.Foundation.NativePhotonCoupledOperator

noncomputable section
namespace RecognitionPhysics.Derivation.Foundation.NativeOriginalSourcePreparationPulseErrorFloor
open NativePhotonCoupledOperator
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem quadratic_difference_bound (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (x y : A.domain) :
    |(inner ℂ (x : E) (A x)).re - (inner ℂ (y : E) (A y)).re| ≤
      (‖A x‖ + ‖A y‖) * ‖(x : E) - (y : E)‖ := by
  have hs := selfAdjoint_formal A hA
  have hi : inner ℂ (x : E) (A x) - inner ℂ (y : E) (A y) =
      inner ℂ ((x : E) - (y : E)) (A x) +
        inner ℂ (A y) ((x : E) - (y : E)) := by
    simp only [inner_sub_left, inner_sub_right]
    rw [hs y x, hs y y]
    abel
  calc
    _ = |(inner ℂ (x : E) (A x) - inner ℂ (y : E) (A y)).re| := by
      rw [Complex.sub_re]
    _ ≤ ‖inner ℂ (x : E) (A x) - inner ℂ (y : E) (A y)‖ :=
      Complex.abs_re_le_norm _
    _ ≤ ‖inner ℂ ((x : E) - (y : E)) (A x)‖ +
        ‖inner ℂ (A y) ((x : E) - (y : E))‖ := by
      rw [hi]
      exact norm_add_le _ _
    _ ≤ ‖(x : E) - (y : E)‖ * ‖A x‖ +
        ‖A y‖ * ‖(x : E) - (y : E)‖ :=
      add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
    _ = _ := by ring

end RecognitionPhysics.Derivation.Foundation.NativeOriginalSourcePreparationPulseErrorFloor
