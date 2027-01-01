import RecognitionPhysics.Derivation.Cost

/-!
# Using supplied bounds

JensenSketch includes matching upper and lower bounds on the axis.
This instance applies antisymmetry to those two hypotheses.
-/

namespace RecognitionPhysics.Derivation
namespace Cost

instance (priority := 95) averagingAgree_of_jensen {F : ℝ → ℝ} [JensenSketch F] :
  AveragingAgree F :=
  ⟨by
    intro t
    exact le_antisymm (JensenSketch.axis_upper (F:=F) t) (JensenSketch.axis_lower (F:=F) t)⟩

end Cost
end RecognitionPhysics.Derivation
