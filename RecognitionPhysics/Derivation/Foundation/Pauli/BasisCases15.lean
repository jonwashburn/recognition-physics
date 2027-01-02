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

theorem basis_block_15_mem (j : Fin 64) :
    f (basis ⟨64 * 15 + j.val, by have := j.isLt; omega⟩) ∈ S := by
  fin_cases j
  · exact basis_0960_mem S f hgen
  · exact basis_0961_mem S f hgen
  · exact basis_0962_mem S f hgen
  · exact basis_0963_mem S f hgen
  · exact basis_0964_mem S f hgen
  · exact basis_0965_mem S f hgen
  · exact basis_0966_mem S f hgen
  · exact basis_0967_mem S f hgen
  · exact basis_0968_mem S f hgen
  · exact basis_0969_mem S f hgen
  · exact basis_0970_mem S f hgen
  · exact basis_0971_mem S f hgen
  · exact basis_0972_mem S f hgen
  · exact basis_0973_mem S f hgen
  · exact basis_0974_mem S f hgen
  · exact basis_0975_mem S f hgen
  · exact basis_0976_mem S f hgen
  · exact basis_0977_mem S f hgen
  · exact basis_0978_mem S f hgen
  · exact basis_0979_mem S f hgen
  · exact basis_0980_mem S f hgen
  · exact basis_0981_mem S f hgen
  · exact basis_0982_mem S f hgen
  · exact basis_0983_mem S f hgen
  · exact basis_0984_mem S f hgen
  · exact basis_0985_mem S f hgen
  · exact basis_0986_mem S f hgen
  · exact basis_0987_mem S f hgen
  · exact basis_0988_mem S f hgen
  · exact basis_0989_mem S f hgen
  · exact basis_0990_mem S f hgen
  · exact basis_0991_mem S f hgen
  · exact basis_0992_mem S f hgen
  · exact basis_0993_mem S f hgen
  · exact basis_0994_mem S f hgen
  · exact basis_0995_mem S f hgen
  · exact basis_0996_mem S f hgen
  · exact basis_0997_mem S f hgen
  · exact basis_0998_mem S f hgen
  · exact basis_0999_mem S f hgen
  · exact basis_1000_mem S f hgen
  · exact basis_1001_mem S f hgen
  · exact basis_1002_mem S f hgen
  · exact basis_1003_mem S f hgen
  · exact basis_1004_mem S f hgen
  · exact basis_1005_mem S f hgen
  · exact basis_1006_mem S f hgen
  · exact basis_1007_mem S f hgen
  · exact basis_1008_mem S f hgen
  · exact basis_1009_mem S f hgen
  · exact basis_1010_mem S f hgen
  · exact basis_1011_mem S f hgen
  · exact basis_1012_mem S f hgen
  · exact basis_1013_mem S f hgen
  · exact basis_1014_mem S f hgen
  · exact basis_1015_mem S f hgen
  · exact basis_1016_mem S f hgen
  · exact basis_1017_mem S f hgen
  · exact basis_1018_mem S f hgen
  · exact basis_1019_mem S f hgen
  · exact basis_1020_mem S f hgen
  · exact basis_1021_mem S f hgen
  · exact basis_1022_mem S f hgen
  · exact basis_1023_mem S f hgen

end
end RecognitionPhysics.Derivation.Foundation.NativeRetainedPauliCertificate
