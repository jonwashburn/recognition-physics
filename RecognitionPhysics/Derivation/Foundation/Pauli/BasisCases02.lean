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

theorem basis_block_02_mem (j : Fin 64) :
    f (basis ⟨64 * 2 + j.val, by have := j.isLt; omega⟩) ∈ S := by
  fin_cases j
  · exact basis_0128_mem S f hgen
  · exact basis_0129_mem S f hgen
  · exact basis_0130_mem S f hgen
  · exact basis_0131_mem S f hgen
  · exact basis_0132_mem S f hgen
  · exact basis_0133_mem S f hgen
  · exact basis_0134_mem S f hgen
  · exact basis_0135_mem S f hgen
  · exact basis_0136_mem S f hgen
  · exact basis_0137_mem S f hgen
  · exact basis_0138_mem S f hgen
  · exact basis_0139_mem S f hgen
  · exact basis_0140_mem S f hgen
  · exact basis_0141_mem S f hgen
  · exact basis_0142_mem S f hgen
  · exact basis_0143_mem S f hgen
  · exact basis_0144_mem S f hgen
  · exact basis_0145_mem S f hgen
  · exact basis_0146_mem S f hgen
  · exact basis_0147_mem S f hgen
  · exact basis_0148_mem S f hgen
  · exact basis_0149_mem S f hgen
  · exact basis_0150_mem S f hgen
  · exact basis_0151_mem S f hgen
  · exact basis_0152_mem S f hgen
  · exact basis_0153_mem S f hgen
  · exact basis_0154_mem S f hgen
  · exact basis_0155_mem S f hgen
  · exact basis_0156_mem S f hgen
  · exact basis_0157_mem S f hgen
  · exact basis_0158_mem S f hgen
  · exact basis_0159_mem S f hgen
  · exact basis_0160_mem S f hgen
  · exact basis_0161_mem S f hgen
  · exact basis_0162_mem S f hgen
  · exact basis_0163_mem S f hgen
  · exact basis_0164_mem S f hgen
  · exact basis_0165_mem S f hgen
  · exact basis_0166_mem S f hgen
  · exact basis_0167_mem S f hgen
  · exact basis_0168_mem S f hgen
  · exact basis_0169_mem S f hgen
  · exact basis_0170_mem S f hgen
  · exact basis_0171_mem S f hgen
  · exact basis_0172_mem S f hgen
  · exact basis_0173_mem S f hgen
  · exact basis_0174_mem S f hgen
  · exact basis_0175_mem S f hgen
  · exact basis_0176_mem S f hgen
  · exact basis_0177_mem S f hgen
  · exact basis_0178_mem S f hgen
  · exact basis_0179_mem S f hgen
  · exact basis_0180_mem S f hgen
  · exact basis_0181_mem S f hgen
  · exact basis_0182_mem S f hgen
  · exact basis_0183_mem S f hgen
  · exact basis_0184_mem S f hgen
  · exact basis_0185_mem S f hgen
  · exact basis_0186_mem S f hgen
  · exact basis_0187_mem S f hgen
  · exact basis_0188_mem S f hgen
  · exact basis_0189_mem S f hgen
  · exact basis_0190_mem S f hgen
  · exact basis_0191_mem S f hgen

end
end RecognitionPhysics.Derivation.Foundation.NativeRetainedPauliCertificate
