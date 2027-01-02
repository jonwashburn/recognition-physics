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

theorem basis_block_13_mem (j : Fin 64) :
    f (basis ⟨64 * 13 + j.val, by have := j.isLt; omega⟩) ∈ S := by
  fin_cases j
  · exact basis_0832_mem S f hgen
  · exact basis_0833_mem S f hgen
  · exact basis_0834_mem S f hgen
  · exact basis_0835_mem S f hgen
  · exact basis_0836_mem S f hgen
  · exact basis_0837_mem S f hgen
  · exact basis_0838_mem S f hgen
  · exact basis_0839_mem S f hgen
  · exact basis_0840_mem S f hgen
  · exact basis_0841_mem S f hgen
  · exact basis_0842_mem S f hgen
  · exact basis_0843_mem S f hgen
  · exact basis_0844_mem S f hgen
  · exact basis_0845_mem S f hgen
  · exact basis_0846_mem S f hgen
  · exact basis_0847_mem S f hgen
  · exact basis_0848_mem S f hgen
  · exact basis_0849_mem S f hgen
  · exact basis_0850_mem S f hgen
  · exact basis_0851_mem S f hgen
  · exact basis_0852_mem S f hgen
  · exact basis_0853_mem S f hgen
  · exact basis_0854_mem S f hgen
  · exact basis_0855_mem S f hgen
  · exact basis_0856_mem S f hgen
  · exact basis_0857_mem S f hgen
  · exact basis_0858_mem S f hgen
  · exact basis_0859_mem S f hgen
  · exact basis_0860_mem S f hgen
  · exact basis_0861_mem S f hgen
  · exact basis_0862_mem S f hgen
  · exact basis_0863_mem S f hgen
  · exact basis_0864_mem S f hgen
  · exact basis_0865_mem S f hgen
  · exact basis_0866_mem S f hgen
  · exact basis_0867_mem S f hgen
  · exact basis_0868_mem S f hgen
  · exact basis_0869_mem S f hgen
  · exact basis_0870_mem S f hgen
  · exact basis_0871_mem S f hgen
  · exact basis_0872_mem S f hgen
  · exact basis_0873_mem S f hgen
  · exact basis_0874_mem S f hgen
  · exact basis_0875_mem S f hgen
  · exact basis_0876_mem S f hgen
  · exact basis_0877_mem S f hgen
  · exact basis_0878_mem S f hgen
  · exact basis_0879_mem S f hgen
  · exact basis_0880_mem S f hgen
  · exact basis_0881_mem S f hgen
  · exact basis_0882_mem S f hgen
  · exact basis_0883_mem S f hgen
  · exact basis_0884_mem S f hgen
  · exact basis_0885_mem S f hgen
  · exact basis_0886_mem S f hgen
  · exact basis_0887_mem S f hgen
  · exact basis_0888_mem S f hgen
  · exact basis_0889_mem S f hgen
  · exact basis_0890_mem S f hgen
  · exact basis_0891_mem S f hgen
  · exact basis_0892_mem S f hgen
  · exact basis_0893_mem S f hgen
  · exact basis_0894_mem S f hgen
  · exact basis_0895_mem S f hgen

end
end RecognitionPhysics.Derivation.Foundation.NativeRetainedPauliCertificate
