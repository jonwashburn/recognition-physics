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

theorem basis_block_11_mem (j : Fin 64) :
    f (basis ⟨64 * 11 + j.val, by have := j.isLt; omega⟩) ∈ S := by
  fin_cases j
  · exact basis_0704_mem S f hgen
  · exact basis_0705_mem S f hgen
  · exact basis_0706_mem S f hgen
  · exact basis_0707_mem S f hgen
  · exact basis_0708_mem S f hgen
  · exact basis_0709_mem S f hgen
  · exact basis_0710_mem S f hgen
  · exact basis_0711_mem S f hgen
  · exact basis_0712_mem S f hgen
  · exact basis_0713_mem S f hgen
  · exact basis_0714_mem S f hgen
  · exact basis_0715_mem S f hgen
  · exact basis_0716_mem S f hgen
  · exact basis_0717_mem S f hgen
  · exact basis_0718_mem S f hgen
  · exact basis_0719_mem S f hgen
  · exact basis_0720_mem S f hgen
  · exact basis_0721_mem S f hgen
  · exact basis_0722_mem S f hgen
  · exact basis_0723_mem S f hgen
  · exact basis_0724_mem S f hgen
  · exact basis_0725_mem S f hgen
  · exact basis_0726_mem S f hgen
  · exact basis_0727_mem S f hgen
  · exact basis_0728_mem S f hgen
  · exact basis_0729_mem S f hgen
  · exact basis_0730_mem S f hgen
  · exact basis_0731_mem S f hgen
  · exact basis_0732_mem S f hgen
  · exact basis_0733_mem S f hgen
  · exact basis_0734_mem S f hgen
  · exact basis_0735_mem S f hgen
  · exact basis_0736_mem S f hgen
  · exact basis_0737_mem S f hgen
  · exact basis_0738_mem S f hgen
  · exact basis_0739_mem S f hgen
  · exact basis_0740_mem S f hgen
  · exact basis_0741_mem S f hgen
  · exact basis_0742_mem S f hgen
  · exact basis_0743_mem S f hgen
  · exact basis_0744_mem S f hgen
  · exact basis_0745_mem S f hgen
  · exact basis_0746_mem S f hgen
  · exact basis_0747_mem S f hgen
  · exact basis_0748_mem S f hgen
  · exact basis_0749_mem S f hgen
  · exact basis_0750_mem S f hgen
  · exact basis_0751_mem S f hgen
  · exact basis_0752_mem S f hgen
  · exact basis_0753_mem S f hgen
  · exact basis_0754_mem S f hgen
  · exact basis_0755_mem S f hgen
  · exact basis_0756_mem S f hgen
  · exact basis_0757_mem S f hgen
  · exact basis_0758_mem S f hgen
  · exact basis_0759_mem S f hgen
  · exact basis_0760_mem S f hgen
  · exact basis_0761_mem S f hgen
  · exact basis_0762_mem S f hgen
  · exact basis_0763_mem S f hgen
  · exact basis_0764_mem S f hgen
  · exact basis_0765_mem S f hgen
  · exact basis_0766_mem S f hgen
  · exact basis_0767_mem S f hgen

end
end RecognitionPhysics.Derivation.Foundation.NativeRetainedPauliCertificate
