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

theorem basis_block_14_mem (j : Fin 64) :
    f (basis ⟨64 * 14 + j.val, by have := j.isLt; omega⟩) ∈ S := by
  fin_cases j
  · exact basis_0896_mem S f hgen
  · exact basis_0897_mem S f hgen
  · exact basis_0898_mem S f hgen
  · exact basis_0899_mem S f hgen
  · exact basis_0900_mem S f hgen
  · exact basis_0901_mem S f hgen
  · exact basis_0902_mem S f hgen
  · exact basis_0903_mem S f hgen
  · exact basis_0904_mem S f hgen
  · exact basis_0905_mem S f hgen
  · exact basis_0906_mem S f hgen
  · exact basis_0907_mem S f hgen
  · exact basis_0908_mem S f hgen
  · exact basis_0909_mem S f hgen
  · exact basis_0910_mem S f hgen
  · exact basis_0911_mem S f hgen
  · exact basis_0912_mem S f hgen
  · exact basis_0913_mem S f hgen
  · exact basis_0914_mem S f hgen
  · exact basis_0915_mem S f hgen
  · exact basis_0916_mem S f hgen
  · exact basis_0917_mem S f hgen
  · exact basis_0918_mem S f hgen
  · exact basis_0919_mem S f hgen
  · exact basis_0920_mem S f hgen
  · exact basis_0921_mem S f hgen
  · exact basis_0922_mem S f hgen
  · exact basis_0923_mem S f hgen
  · exact basis_0924_mem S f hgen
  · exact basis_0925_mem S f hgen
  · exact basis_0926_mem S f hgen
  · exact basis_0927_mem S f hgen
  · exact basis_0928_mem S f hgen
  · exact basis_0929_mem S f hgen
  · exact basis_0930_mem S f hgen
  · exact basis_0931_mem S f hgen
  · exact basis_0932_mem S f hgen
  · exact basis_0933_mem S f hgen
  · exact basis_0934_mem S f hgen
  · exact basis_0935_mem S f hgen
  · exact basis_0936_mem S f hgen
  · exact basis_0937_mem S f hgen
  · exact basis_0938_mem S f hgen
  · exact basis_0939_mem S f hgen
  · exact basis_0940_mem S f hgen
  · exact basis_0941_mem S f hgen
  · exact basis_0942_mem S f hgen
  · exact basis_0943_mem S f hgen
  · exact basis_0944_mem S f hgen
  · exact basis_0945_mem S f hgen
  · exact basis_0946_mem S f hgen
  · exact basis_0947_mem S f hgen
  · exact basis_0948_mem S f hgen
  · exact basis_0949_mem S f hgen
  · exact basis_0950_mem S f hgen
  · exact basis_0951_mem S f hgen
  · exact basis_0952_mem S f hgen
  · exact basis_0953_mem S f hgen
  · exact basis_0954_mem S f hgen
  · exact basis_0955_mem S f hgen
  · exact basis_0956_mem S f hgen
  · exact basis_0957_mem S f hgen
  · exact basis_0958_mem S f hgen
  · exact basis_0959_mem S f hgen

end
end RecognitionPhysics.Derivation.Foundation.NativeRetainedPauliCertificate
