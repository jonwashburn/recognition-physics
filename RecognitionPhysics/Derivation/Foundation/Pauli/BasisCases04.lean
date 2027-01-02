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

theorem basis_block_04_mem (j : Fin 64) :
    f (basis ⟨64 * 4 + j.val, by have := j.isLt; omega⟩) ∈ S := by
  fin_cases j
  · exact basis_0256_mem S f hgen
  · exact basis_0257_mem S f hgen
  · exact basis_0258_mem S f hgen
  · exact basis_0259_mem S f hgen
  · exact basis_0260_mem S f hgen
  · exact basis_0261_mem S f hgen
  · exact basis_0262_mem S f hgen
  · exact basis_0263_mem S f hgen
  · exact basis_0264_mem S f hgen
  · exact basis_0265_mem S f hgen
  · exact basis_0266_mem S f hgen
  · exact basis_0267_mem S f hgen
  · exact basis_0268_mem S f hgen
  · exact basis_0269_mem S f hgen
  · exact basis_0270_mem S f hgen
  · exact basis_0271_mem S f hgen
  · exact basis_0272_mem S f hgen
  · exact basis_0273_mem S f hgen
  · exact basis_0274_mem S f hgen
  · exact basis_0275_mem S f hgen
  · exact basis_0276_mem S f hgen
  · exact basis_0277_mem S f hgen
  · exact basis_0278_mem S f hgen
  · exact basis_0279_mem S f hgen
  · exact basis_0280_mem S f hgen
  · exact basis_0281_mem S f hgen
  · exact basis_0282_mem S f hgen
  · exact basis_0283_mem S f hgen
  · exact basis_0284_mem S f hgen
  · exact basis_0285_mem S f hgen
  · exact basis_0286_mem S f hgen
  · exact basis_0287_mem S f hgen
  · exact basis_0288_mem S f hgen
  · exact basis_0289_mem S f hgen
  · exact basis_0290_mem S f hgen
  · exact basis_0291_mem S f hgen
  · exact basis_0292_mem S f hgen
  · exact basis_0293_mem S f hgen
  · exact basis_0294_mem S f hgen
  · exact basis_0295_mem S f hgen
  · exact basis_0296_mem S f hgen
  · exact basis_0297_mem S f hgen
  · exact basis_0298_mem S f hgen
  · exact basis_0299_mem S f hgen
  · exact basis_0300_mem S f hgen
  · exact basis_0301_mem S f hgen
  · exact basis_0302_mem S f hgen
  · exact basis_0303_mem S f hgen
  · exact basis_0304_mem S f hgen
  · exact basis_0305_mem S f hgen
  · exact basis_0306_mem S f hgen
  · exact basis_0307_mem S f hgen
  · exact basis_0308_mem S f hgen
  · exact basis_0309_mem S f hgen
  · exact basis_0310_mem S f hgen
  · exact basis_0311_mem S f hgen
  · exact basis_0312_mem S f hgen
  · exact basis_0313_mem S f hgen
  · exact basis_0314_mem S f hgen
  · exact basis_0315_mem S f hgen
  · exact basis_0316_mem S f hgen
  · exact basis_0317_mem S f hgen
  · exact basis_0318_mem S f hgen
  · exact basis_0319_mem S f hgen

end
end RecognitionPhysics.Derivation.Foundation.NativeRetainedPauliCertificate
