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

theorem basis_block_00_mem (j : Fin 64) :
    f (basis ⟨64 * 0 + j.val, by have := j.isLt; omega⟩) ∈ S := by
  fin_cases j
  · exact basis_0000_mem S f
  · exact basis_0001_mem S f hgen
  · exact basis_0002_mem S f hgen
  · exact basis_0003_mem S f hgen
  · exact basis_0004_mem S f hgen
  · exact basis_0005_mem S f hgen
  · exact basis_0006_mem S f hgen
  · exact basis_0007_mem S f hgen
  · exact basis_0008_mem S f hgen
  · exact basis_0009_mem S f hgen
  · exact basis_0010_mem S f hgen
  · exact basis_0011_mem S f hgen
  · exact basis_0012_mem S f hgen
  · exact basis_0013_mem S f hgen
  · exact basis_0014_mem S f hgen
  · exact basis_0015_mem S f hgen
  · exact basis_0016_mem S f hgen
  · exact basis_0017_mem S f hgen
  · exact basis_0018_mem S f hgen
  · exact basis_0019_mem S f hgen
  · exact basis_0020_mem S f hgen
  · exact basis_0021_mem S f hgen
  · exact basis_0022_mem S f hgen
  · exact basis_0023_mem S f hgen
  · exact basis_0024_mem S f hgen
  · exact basis_0025_mem S f hgen
  · exact basis_0026_mem S f hgen
  · exact basis_0027_mem S f hgen
  · exact basis_0028_mem S f hgen
  · exact basis_0029_mem S f hgen
  · exact basis_0030_mem S f hgen
  · exact basis_0031_mem S f hgen
  · exact basis_0032_mem S f hgen
  · exact basis_0033_mem S f hgen
  · exact basis_0034_mem S f hgen
  · exact basis_0035_mem S f hgen
  · exact basis_0036_mem S f hgen
  · exact basis_0037_mem S f hgen
  · exact basis_0038_mem S f hgen
  · exact basis_0039_mem S f hgen
  · exact basis_0040_mem S f hgen
  · exact basis_0041_mem S f hgen
  · exact basis_0042_mem S f hgen
  · exact basis_0043_mem S f hgen
  · exact basis_0044_mem S f hgen
  · exact basis_0045_mem S f hgen
  · exact basis_0046_mem S f hgen
  · exact basis_0047_mem S f hgen
  · exact basis_0048_mem S f hgen
  · exact basis_0049_mem S f hgen
  · exact basis_0050_mem S f hgen
  · exact basis_0051_mem S f hgen
  · exact basis_0052_mem S f hgen
  · exact basis_0053_mem S f hgen
  · exact basis_0054_mem S f hgen
  · exact basis_0055_mem S f hgen
  · exact basis_0056_mem S f hgen
  · exact basis_0057_mem S f hgen
  · exact basis_0058_mem S f hgen
  · exact basis_0059_mem S f hgen
  · exact basis_0060_mem S f hgen
  · exact basis_0061_mem S f hgen
  · exact basis_0062_mem S f hgen
  · exact basis_0063_mem S f hgen

end
end RecognitionPhysics.Derivation.Foundation.NativeRetainedPauliCertificate
