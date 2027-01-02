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

theorem basis_block_12_mem (j : Fin 64) :
    f (basis ⟨64 * 12 + j.val, by have := j.isLt; omega⟩) ∈ S := by
  fin_cases j
  · exact basis_0768_mem S f hgen
  · exact basis_0769_mem S f hgen
  · exact basis_0770_mem S f hgen
  · exact basis_0771_mem S f hgen
  · exact basis_0772_mem S f hgen
  · exact basis_0773_mem S f hgen
  · exact basis_0774_mem S f hgen
  · exact basis_0775_mem S f hgen
  · exact basis_0776_mem S f hgen
  · exact basis_0777_mem S f hgen
  · exact basis_0778_mem S f hgen
  · exact basis_0779_mem S f hgen
  · exact basis_0780_mem S f hgen
  · exact basis_0781_mem S f hgen
  · exact basis_0782_mem S f hgen
  · exact basis_0783_mem S f hgen
  · exact basis_0784_mem S f hgen
  · exact basis_0785_mem S f hgen
  · exact basis_0786_mem S f hgen
  · exact basis_0787_mem S f hgen
  · exact basis_0788_mem S f hgen
  · exact basis_0789_mem S f hgen
  · exact basis_0790_mem S f hgen
  · exact basis_0791_mem S f hgen
  · exact basis_0792_mem S f hgen
  · exact basis_0793_mem S f hgen
  · exact basis_0794_mem S f hgen
  · exact basis_0795_mem S f hgen
  · exact basis_0796_mem S f hgen
  · exact basis_0797_mem S f hgen
  · exact basis_0798_mem S f hgen
  · exact basis_0799_mem S f hgen
  · exact basis_0800_mem S f hgen
  · exact basis_0801_mem S f hgen
  · exact basis_0802_mem S f hgen
  · exact basis_0803_mem S f hgen
  · exact basis_0804_mem S f hgen
  · exact basis_0805_mem S f hgen
  · exact basis_0806_mem S f hgen
  · exact basis_0807_mem S f hgen
  · exact basis_0808_mem S f hgen
  · exact basis_0809_mem S f hgen
  · exact basis_0810_mem S f hgen
  · exact basis_0811_mem S f hgen
  · exact basis_0812_mem S f hgen
  · exact basis_0813_mem S f hgen
  · exact basis_0814_mem S f hgen
  · exact basis_0815_mem S f hgen
  · exact basis_0816_mem S f hgen
  · exact basis_0817_mem S f hgen
  · exact basis_0818_mem S f hgen
  · exact basis_0819_mem S f hgen
  · exact basis_0820_mem S f hgen
  · exact basis_0821_mem S f hgen
  · exact basis_0822_mem S f hgen
  · exact basis_0823_mem S f hgen
  · exact basis_0824_mem S f hgen
  · exact basis_0825_mem S f hgen
  · exact basis_0826_mem S f hgen
  · exact basis_0827_mem S f hgen
  · exact basis_0828_mem S f hgen
  · exact basis_0829_mem S f hgen
  · exact basis_0830_mem S f hgen
  · exact basis_0831_mem S f hgen

end
end RecognitionPhysics.Derivation.Foundation.NativeRetainedPauliCertificate
