import Mathlib

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum

theorem sixth_shape_one_term (a b c : ℝ) (h : a + b + c = 1) :
    -(1 - (a ^ 2 + b ^ 2 + c ^ 2)) / 40 + a * b * c / 20 = -(1 - (a ^ 3 + b ^ 3 + c ^ 3)) / 60 := by
  obtain rfl : c = 1 - a - b := by linarith
  ring

end RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum
