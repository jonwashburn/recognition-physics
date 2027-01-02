import RecognitionPhysics.Derivation.Foundation.Pauli.BasisMembershipPart15

namespace RecognitionPhysics.Derivation.Foundation.NativeRetainedPauliCertificate
open Matrix
open scoped BigOperators
set_option maxRecDepth 20000
set_option maxHeartbeats 0
open NativeFiniteReadAlgebraTools
noncomputable section
variable {A : Type*} [Ring A] [Algebra ℂ A]
variable (S : Subalgebra ℂ A) (f : BlockInt →+* A)
variable (hgen : ∀ g : Fin 15, f (generator g) ∈ S)
include hgen

theorem basis_block_01_mem (j : Fin 64) :
    f (basis ⟨64 * 1 + j.val, by have := j.isLt; omega⟩) ∈ S := by
  fin_cases j
  · exact basis_0064_mem S f hgen
  · exact basis_0065_mem S f hgen
  · exact basis_0066_mem S f hgen
  · exact basis_0067_mem S f hgen
  · exact basis_0068_mem S f hgen
  · exact basis_0069_mem S f hgen
  · exact basis_0070_mem S f hgen
  · exact basis_0071_mem S f hgen
  · exact basis_0072_mem S f hgen
  · exact basis_0073_mem S f hgen
  · exact basis_0074_mem S f hgen
  · exact basis_0075_mem S f hgen
  · exact basis_0076_mem S f hgen
  · exact basis_0077_mem S f hgen
  · exact basis_0078_mem S f hgen
  · exact basis_0079_mem S f hgen
  · exact basis_0080_mem S f hgen
  · exact basis_0081_mem S f hgen
  · exact basis_0082_mem S f hgen
  · exact basis_0083_mem S f hgen
  · exact basis_0084_mem S f hgen
  · exact basis_0085_mem S f hgen
  · exact basis_0086_mem S f hgen
  · exact basis_0087_mem S f hgen
  · exact basis_0088_mem S f hgen
  · exact basis_0089_mem S f hgen
  · exact basis_0090_mem S f hgen
  · exact basis_0091_mem S f hgen
  · exact basis_0092_mem S f hgen
  · exact basis_0093_mem S f hgen
  · exact basis_0094_mem S f hgen
  · exact basis_0095_mem S f hgen
  · exact basis_0096_mem S f hgen
  · exact basis_0097_mem S f hgen
  · exact basis_0098_mem S f hgen
  · exact basis_0099_mem S f hgen
  · exact basis_0100_mem S f hgen
  · exact basis_0101_mem S f hgen
  · exact basis_0102_mem S f hgen
  · exact basis_0103_mem S f hgen
  · exact basis_0104_mem S f hgen
  · exact basis_0105_mem S f hgen
  · exact basis_0106_mem S f hgen
  · exact basis_0107_mem S f hgen
  · exact basis_0108_mem S f hgen
  · exact basis_0109_mem S f hgen
  · exact basis_0110_mem S f hgen
  · exact basis_0111_mem S f hgen
  · exact basis_0112_mem S f hgen
  · exact basis_0113_mem S f hgen
  · exact basis_0114_mem S f hgen
  · exact basis_0115_mem S f hgen
  · exact basis_0116_mem S f hgen
  · exact basis_0117_mem S f hgen
  · exact basis_0118_mem S f hgen
  · exact basis_0119_mem S f hgen
  · exact basis_0120_mem S f hgen
  · exact basis_0121_mem S f hgen
  · exact basis_0122_mem S f hgen
  · exact basis_0123_mem S f hgen
  · exact basis_0124_mem S f hgen
  · exact basis_0125_mem S f hgen
  · exact basis_0126_mem S f hgen
  · exact basis_0127_mem S f hgen

end
end RecognitionPhysics.Derivation.Foundation.NativeRetainedPauliCertificate
