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

theorem basis_block_03_mem (j : Fin 64) :
    f (basis ⟨64 * 3 + j.val, by have := j.isLt; omega⟩) ∈ S := by
  fin_cases j
  · exact basis_0192_mem S f hgen
  · exact basis_0193_mem S f hgen
  · exact basis_0194_mem S f hgen
  · exact basis_0195_mem S f hgen
  · exact basis_0196_mem S f hgen
  · exact basis_0197_mem S f hgen
  · exact basis_0198_mem S f hgen
  · exact basis_0199_mem S f hgen
  · exact basis_0200_mem S f hgen
  · exact basis_0201_mem S f hgen
  · exact basis_0202_mem S f hgen
  · exact basis_0203_mem S f hgen
  · exact basis_0204_mem S f hgen
  · exact basis_0205_mem S f hgen
  · exact basis_0206_mem S f hgen
  · exact basis_0207_mem S f hgen
  · exact basis_0208_mem S f hgen
  · exact basis_0209_mem S f hgen
  · exact basis_0210_mem S f hgen
  · exact basis_0211_mem S f hgen
  · exact basis_0212_mem S f hgen
  · exact basis_0213_mem S f hgen
  · exact basis_0214_mem S f hgen
  · exact basis_0215_mem S f hgen
  · exact basis_0216_mem S f hgen
  · exact basis_0217_mem S f hgen
  · exact basis_0218_mem S f hgen
  · exact basis_0219_mem S f hgen
  · exact basis_0220_mem S f hgen
  · exact basis_0221_mem S f hgen
  · exact basis_0222_mem S f hgen
  · exact basis_0223_mem S f hgen
  · exact basis_0224_mem S f hgen
  · exact basis_0225_mem S f hgen
  · exact basis_0226_mem S f hgen
  · exact basis_0227_mem S f hgen
  · exact basis_0228_mem S f hgen
  · exact basis_0229_mem S f hgen
  · exact basis_0230_mem S f hgen
  · exact basis_0231_mem S f hgen
  · exact basis_0232_mem S f hgen
  · exact basis_0233_mem S f hgen
  · exact basis_0234_mem S f hgen
  · exact basis_0235_mem S f hgen
  · exact basis_0236_mem S f hgen
  · exact basis_0237_mem S f hgen
  · exact basis_0238_mem S f hgen
  · exact basis_0239_mem S f hgen
  · exact basis_0240_mem S f hgen
  · exact basis_0241_mem S f hgen
  · exact basis_0242_mem S f hgen
  · exact basis_0243_mem S f hgen
  · exact basis_0244_mem S f hgen
  · exact basis_0245_mem S f hgen
  · exact basis_0246_mem S f hgen
  · exact basis_0247_mem S f hgen
  · exact basis_0248_mem S f hgen
  · exact basis_0249_mem S f hgen
  · exact basis_0250_mem S f hgen
  · exact basis_0251_mem S f hgen
  · exact basis_0252_mem S f hgen
  · exact basis_0253_mem S f hgen
  · exact basis_0254_mem S f hgen
  · exact basis_0255_mem S f hgen

end
end RecognitionPhysics.Derivation.Foundation.NativeRetainedPauliCertificate
