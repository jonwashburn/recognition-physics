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

theorem basis_block_08_mem (j : Fin 64) :
    f (basis ⟨64 * 8 + j.val, by have := j.isLt; omega⟩) ∈ S := by
  fin_cases j
  · exact basis_0512_mem S f hgen
  · exact basis_0513_mem S f hgen
  · exact basis_0514_mem S f hgen
  · exact basis_0515_mem S f hgen
  · exact basis_0516_mem S f hgen
  · exact basis_0517_mem S f hgen
  · exact basis_0518_mem S f hgen
  · exact basis_0519_mem S f hgen
  · exact basis_0520_mem S f hgen
  · exact basis_0521_mem S f hgen
  · exact basis_0522_mem S f hgen
  · exact basis_0523_mem S f hgen
  · exact basis_0524_mem S f hgen
  · exact basis_0525_mem S f hgen
  · exact basis_0526_mem S f hgen
  · exact basis_0527_mem S f hgen
  · exact basis_0528_mem S f hgen
  · exact basis_0529_mem S f hgen
  · exact basis_0530_mem S f hgen
  · exact basis_0531_mem S f hgen
  · exact basis_0532_mem S f hgen
  · exact basis_0533_mem S f hgen
  · exact basis_0534_mem S f hgen
  · exact basis_0535_mem S f hgen
  · exact basis_0536_mem S f hgen
  · exact basis_0537_mem S f hgen
  · exact basis_0538_mem S f hgen
  · exact basis_0539_mem S f hgen
  · exact basis_0540_mem S f hgen
  · exact basis_0541_mem S f hgen
  · exact basis_0542_mem S f hgen
  · exact basis_0543_mem S f hgen
  · exact basis_0544_mem S f hgen
  · exact basis_0545_mem S f hgen
  · exact basis_0546_mem S f hgen
  · exact basis_0547_mem S f hgen
  · exact basis_0548_mem S f hgen
  · exact basis_0549_mem S f hgen
  · exact basis_0550_mem S f hgen
  · exact basis_0551_mem S f hgen
  · exact basis_0552_mem S f hgen
  · exact basis_0553_mem S f hgen
  · exact basis_0554_mem S f hgen
  · exact basis_0555_mem S f hgen
  · exact basis_0556_mem S f hgen
  · exact basis_0557_mem S f hgen
  · exact basis_0558_mem S f hgen
  · exact basis_0559_mem S f hgen
  · exact basis_0560_mem S f hgen
  · exact basis_0561_mem S f hgen
  · exact basis_0562_mem S f hgen
  · exact basis_0563_mem S f hgen
  · exact basis_0564_mem S f hgen
  · exact basis_0565_mem S f hgen
  · exact basis_0566_mem S f hgen
  · exact basis_0567_mem S f hgen
  · exact basis_0568_mem S f hgen
  · exact basis_0569_mem S f hgen
  · exact basis_0570_mem S f hgen
  · exact basis_0571_mem S f hgen
  · exact basis_0572_mem S f hgen
  · exact basis_0573_mem S f hgen
  · exact basis_0574_mem S f hgen
  · exact basis_0575_mem S f hgen

end
end RecognitionPhysics.Derivation.Foundation.NativeRetainedPauliCertificate
