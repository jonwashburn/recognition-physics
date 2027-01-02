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

theorem basis_block_09_mem (j : Fin 64) :
    f (basis ⟨64 * 9 + j.val, by have := j.isLt; omega⟩) ∈ S := by
  fin_cases j
  · exact basis_0576_mem S f hgen
  · exact basis_0577_mem S f hgen
  · exact basis_0578_mem S f hgen
  · exact basis_0579_mem S f hgen
  · exact basis_0580_mem S f hgen
  · exact basis_0581_mem S f hgen
  · exact basis_0582_mem S f hgen
  · exact basis_0583_mem S f hgen
  · exact basis_0584_mem S f hgen
  · exact basis_0585_mem S f hgen
  · exact basis_0586_mem S f hgen
  · exact basis_0587_mem S f hgen
  · exact basis_0588_mem S f hgen
  · exact basis_0589_mem S f hgen
  · exact basis_0590_mem S f hgen
  · exact basis_0591_mem S f hgen
  · exact basis_0592_mem S f hgen
  · exact basis_0593_mem S f hgen
  · exact basis_0594_mem S f hgen
  · exact basis_0595_mem S f hgen
  · exact basis_0596_mem S f hgen
  · exact basis_0597_mem S f hgen
  · exact basis_0598_mem S f hgen
  · exact basis_0599_mem S f hgen
  · exact basis_0600_mem S f hgen
  · exact basis_0601_mem S f hgen
  · exact basis_0602_mem S f hgen
  · exact basis_0603_mem S f hgen
  · exact basis_0604_mem S f hgen
  · exact basis_0605_mem S f hgen
  · exact basis_0606_mem S f hgen
  · exact basis_0607_mem S f hgen
  · exact basis_0608_mem S f hgen
  · exact basis_0609_mem S f hgen
  · exact basis_0610_mem S f hgen
  · exact basis_0611_mem S f hgen
  · exact basis_0612_mem S f hgen
  · exact basis_0613_mem S f hgen
  · exact basis_0614_mem S f hgen
  · exact basis_0615_mem S f hgen
  · exact basis_0616_mem S f hgen
  · exact basis_0617_mem S f hgen
  · exact basis_0618_mem S f hgen
  · exact basis_0619_mem S f hgen
  · exact basis_0620_mem S f hgen
  · exact basis_0621_mem S f hgen
  · exact basis_0622_mem S f hgen
  · exact basis_0623_mem S f hgen
  · exact basis_0624_mem S f hgen
  · exact basis_0625_mem S f hgen
  · exact basis_0626_mem S f hgen
  · exact basis_0627_mem S f hgen
  · exact basis_0628_mem S f hgen
  · exact basis_0629_mem S f hgen
  · exact basis_0630_mem S f hgen
  · exact basis_0631_mem S f hgen
  · exact basis_0632_mem S f hgen
  · exact basis_0633_mem S f hgen
  · exact basis_0634_mem S f hgen
  · exact basis_0635_mem S f hgen
  · exact basis_0636_mem S f hgen
  · exact basis_0637_mem S f hgen
  · exact basis_0638_mem S f hgen
  · exact basis_0639_mem S f hgen

end
end RecognitionPhysics.Derivation.Foundation.NativeRetainedPauliCertificate
