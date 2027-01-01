import Mathlib
import RecognitionPhysics.Derivation.Constants

namespace RecognitionPhysics.Derivation
namespace Constants
namespace Dimensions

structure Dimension where
  L : ℤ
  T : ℤ
  M : ℤ
  deriving DecidableEq

def dim_one : Dimension := ⟨0, 0, 0⟩

def dim_L : Dimension := ⟨1, 0, 0⟩

def dim_T : Dimension := ⟨0, 1, 0⟩

def dim_M : Dimension := ⟨0, 0, 1⟩

def dim_c : Dimension := ⟨1, -1, 0⟩

def dim_hbar : Dimension := ⟨2, -1, 1⟩

def dim_G : Dimension := ⟨3, -2, -1⟩

structure DimensionedQuantity where
  value : ℝ
  dim : Dimension

structure PositiveDimensionedQuantity extends DimensionedQuantity where
  value_pos : 0 < value

noncomputable def DimensionedQuantity.mul (q1 q2 : DimensionedQuantity) : DimensionedQuantity :=
  ⟨q1.value * q2.value, ⟨q1.dim.L + q2.dim.L, q1.dim.T + q2.dim.T, q1.dim.M + q2.dim.M⟩⟩

noncomputable def DimensionedQuantity.div (q1 q2 : DimensionedQuantity) : DimensionedQuantity :=
  ⟨q1.value / q2.value, ⟨q1.dim.L - q2.dim.L, q1.dim.T - q2.dim.T, q1.dim.M - q2.dim.M⟩⟩

noncomputable def DimensionedQuantity.sqrt (q : DimensionedQuantity) : DimensionedQuantity :=
  ⟨Real.sqrt q.value, ⟨q.dim.L / 2, q.dim.T / 2, q.dim.M / 2⟩⟩

end Dimensions
end Constants
end RecognitionPhysics.Derivation
