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

theorem basis_block_06_mem (j : Fin 64) :
    f (basis ⟨64 * 6 + j.val, by have := j.isLt; omega⟩) ∈ S := by
  fin_cases j
  · exact basis_0384_mem S f hgen
  · exact basis_0385_mem S f hgen
  · exact basis_0386_mem S f hgen
  · exact basis_0387_mem S f hgen
  · exact basis_0388_mem S f hgen
  · exact basis_0389_mem S f hgen
  · exact basis_0390_mem S f hgen
  · exact basis_0391_mem S f hgen
  · exact basis_0392_mem S f hgen
  · exact basis_0393_mem S f hgen
  · exact basis_0394_mem S f hgen
  · exact basis_0395_mem S f hgen
  · exact basis_0396_mem S f hgen
  · exact basis_0397_mem S f hgen
  · exact basis_0398_mem S f hgen
  · exact basis_0399_mem S f hgen
  · exact basis_0400_mem S f hgen
  · exact basis_0401_mem S f hgen
  · exact basis_0402_mem S f hgen
  · exact basis_0403_mem S f hgen
  · exact basis_0404_mem S f hgen
  · exact basis_0405_mem S f hgen
  · exact basis_0406_mem S f hgen
  · exact basis_0407_mem S f hgen
  · exact basis_0408_mem S f hgen
  · exact basis_0409_mem S f hgen
  · exact basis_0410_mem S f hgen
  · exact basis_0411_mem S f hgen
  · exact basis_0412_mem S f hgen
  · exact basis_0413_mem S f hgen
  · exact basis_0414_mem S f hgen
  · exact basis_0415_mem S f hgen
  · exact basis_0416_mem S f hgen
  · exact basis_0417_mem S f hgen
  · exact basis_0418_mem S f hgen
  · exact basis_0419_mem S f hgen
  · exact basis_0420_mem S f hgen
  · exact basis_0421_mem S f hgen
  · exact basis_0422_mem S f hgen
  · exact basis_0423_mem S f hgen
  · exact basis_0424_mem S f hgen
  · exact basis_0425_mem S f hgen
  · exact basis_0426_mem S f hgen
  · exact basis_0427_mem S f hgen
  · exact basis_0428_mem S f hgen
  · exact basis_0429_mem S f hgen
  · exact basis_0430_mem S f hgen
  · exact basis_0431_mem S f hgen
  · exact basis_0432_mem S f hgen
  · exact basis_0433_mem S f hgen
  · exact basis_0434_mem S f hgen
  · exact basis_0435_mem S f hgen
  · exact basis_0436_mem S f hgen
  · exact basis_0437_mem S f hgen
  · exact basis_0438_mem S f hgen
  · exact basis_0439_mem S f hgen
  · exact basis_0440_mem S f hgen
  · exact basis_0441_mem S f hgen
  · exact basis_0442_mem S f hgen
  · exact basis_0443_mem S f hgen
  · exact basis_0444_mem S f hgen
  · exact basis_0445_mem S f hgen
  · exact basis_0446_mem S f hgen
  · exact basis_0447_mem S f hgen

end
end RecognitionPhysics.Derivation.Foundation.NativeRetainedPauliCertificate
