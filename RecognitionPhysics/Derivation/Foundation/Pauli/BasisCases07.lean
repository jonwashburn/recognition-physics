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

theorem basis_block_07_mem (j : Fin 64) :
    f (basis ⟨64 * 7 + j.val, by have := j.isLt; omega⟩) ∈ S := by
  fin_cases j
  · exact basis_0448_mem S f hgen
  · exact basis_0449_mem S f hgen
  · exact basis_0450_mem S f hgen
  · exact basis_0451_mem S f hgen
  · exact basis_0452_mem S f hgen
  · exact basis_0453_mem S f hgen
  · exact basis_0454_mem S f hgen
  · exact basis_0455_mem S f hgen
  · exact basis_0456_mem S f hgen
  · exact basis_0457_mem S f hgen
  · exact basis_0458_mem S f hgen
  · exact basis_0459_mem S f hgen
  · exact basis_0460_mem S f hgen
  · exact basis_0461_mem S f hgen
  · exact basis_0462_mem S f hgen
  · exact basis_0463_mem S f hgen
  · exact basis_0464_mem S f hgen
  · exact basis_0465_mem S f hgen
  · exact basis_0466_mem S f hgen
  · exact basis_0467_mem S f hgen
  · exact basis_0468_mem S f hgen
  · exact basis_0469_mem S f hgen
  · exact basis_0470_mem S f hgen
  · exact basis_0471_mem S f hgen
  · exact basis_0472_mem S f hgen
  · exact basis_0473_mem S f hgen
  · exact basis_0474_mem S f hgen
  · exact basis_0475_mem S f hgen
  · exact basis_0476_mem S f hgen
  · exact basis_0477_mem S f hgen
  · exact basis_0478_mem S f hgen
  · exact basis_0479_mem S f hgen
  · exact basis_0480_mem S f hgen
  · exact basis_0481_mem S f hgen
  · exact basis_0482_mem S f hgen
  · exact basis_0483_mem S f hgen
  · exact basis_0484_mem S f hgen
  · exact basis_0485_mem S f hgen
  · exact basis_0486_mem S f hgen
  · exact basis_0487_mem S f hgen
  · exact basis_0488_mem S f hgen
  · exact basis_0489_mem S f hgen
  · exact basis_0490_mem S f hgen
  · exact basis_0491_mem S f hgen
  · exact basis_0492_mem S f hgen
  · exact basis_0493_mem S f hgen
  · exact basis_0494_mem S f hgen
  · exact basis_0495_mem S f hgen
  · exact basis_0496_mem S f hgen
  · exact basis_0497_mem S f hgen
  · exact basis_0498_mem S f hgen
  · exact basis_0499_mem S f hgen
  · exact basis_0500_mem S f hgen
  · exact basis_0501_mem S f hgen
  · exact basis_0502_mem S f hgen
  · exact basis_0503_mem S f hgen
  · exact basis_0504_mem S f hgen
  · exact basis_0505_mem S f hgen
  · exact basis_0506_mem S f hgen
  · exact basis_0507_mem S f hgen
  · exact basis_0508_mem S f hgen
  · exact basis_0509_mem S f hgen
  · exact basis_0510_mem S f hgen
  · exact basis_0511_mem S f hgen

end
end RecognitionPhysics.Derivation.Foundation.NativeRetainedPauliCertificate
