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

theorem basis_block_10_mem (j : Fin 64) :
    f (basis ⟨64 * 10 + j.val, by have := j.isLt; omega⟩) ∈ S := by
  fin_cases j
  · exact basis_0640_mem S f hgen
  · exact basis_0641_mem S f hgen
  · exact basis_0642_mem S f hgen
  · exact basis_0643_mem S f hgen
  · exact basis_0644_mem S f hgen
  · exact basis_0645_mem S f hgen
  · exact basis_0646_mem S f hgen
  · exact basis_0647_mem S f hgen
  · exact basis_0648_mem S f hgen
  · exact basis_0649_mem S f hgen
  · exact basis_0650_mem S f hgen
  · exact basis_0651_mem S f hgen
  · exact basis_0652_mem S f hgen
  · exact basis_0653_mem S f hgen
  · exact basis_0654_mem S f hgen
  · exact basis_0655_mem S f hgen
  · exact basis_0656_mem S f hgen
  · exact basis_0657_mem S f hgen
  · exact basis_0658_mem S f hgen
  · exact basis_0659_mem S f hgen
  · exact basis_0660_mem S f hgen
  · exact basis_0661_mem S f hgen
  · exact basis_0662_mem S f hgen
  · exact basis_0663_mem S f hgen
  · exact basis_0664_mem S f hgen
  · exact basis_0665_mem S f hgen
  · exact basis_0666_mem S f hgen
  · exact basis_0667_mem S f hgen
  · exact basis_0668_mem S f hgen
  · exact basis_0669_mem S f hgen
  · exact basis_0670_mem S f hgen
  · exact basis_0671_mem S f hgen
  · exact basis_0672_mem S f hgen
  · exact basis_0673_mem S f hgen
  · exact basis_0674_mem S f hgen
  · exact basis_0675_mem S f hgen
  · exact basis_0676_mem S f hgen
  · exact basis_0677_mem S f hgen
  · exact basis_0678_mem S f hgen
  · exact basis_0679_mem S f hgen
  · exact basis_0680_mem S f hgen
  · exact basis_0681_mem S f hgen
  · exact basis_0682_mem S f hgen
  · exact basis_0683_mem S f hgen
  · exact basis_0684_mem S f hgen
  · exact basis_0685_mem S f hgen
  · exact basis_0686_mem S f hgen
  · exact basis_0687_mem S f hgen
  · exact basis_0688_mem S f hgen
  · exact basis_0689_mem S f hgen
  · exact basis_0690_mem S f hgen
  · exact basis_0691_mem S f hgen
  · exact basis_0692_mem S f hgen
  · exact basis_0693_mem S f hgen
  · exact basis_0694_mem S f hgen
  · exact basis_0695_mem S f hgen
  · exact basis_0696_mem S f hgen
  · exact basis_0697_mem S f hgen
  · exact basis_0698_mem S f hgen
  · exact basis_0699_mem S f hgen
  · exact basis_0700_mem S f hgen
  · exact basis_0701_mem S f hgen
  · exact basis_0702_mem S f hgen
  · exact basis_0703_mem S f hgen

end
end RecognitionPhysics.Derivation.Foundation.NativeRetainedPauliCertificate
