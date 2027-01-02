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

theorem basis_block_05_mem (j : Fin 64) :
    f (basis ⟨64 * 5 + j.val, by have := j.isLt; omega⟩) ∈ S := by
  fin_cases j
  · exact basis_0320_mem S f hgen
  · exact basis_0321_mem S f hgen
  · exact basis_0322_mem S f hgen
  · exact basis_0323_mem S f hgen
  · exact basis_0324_mem S f hgen
  · exact basis_0325_mem S f hgen
  · exact basis_0326_mem S f hgen
  · exact basis_0327_mem S f hgen
  · exact basis_0328_mem S f hgen
  · exact basis_0329_mem S f hgen
  · exact basis_0330_mem S f hgen
  · exact basis_0331_mem S f hgen
  · exact basis_0332_mem S f hgen
  · exact basis_0333_mem S f hgen
  · exact basis_0334_mem S f hgen
  · exact basis_0335_mem S f hgen
  · exact basis_0336_mem S f hgen
  · exact basis_0337_mem S f hgen
  · exact basis_0338_mem S f hgen
  · exact basis_0339_mem S f hgen
  · exact basis_0340_mem S f hgen
  · exact basis_0341_mem S f hgen
  · exact basis_0342_mem S f hgen
  · exact basis_0343_mem S f hgen
  · exact basis_0344_mem S f hgen
  · exact basis_0345_mem S f hgen
  · exact basis_0346_mem S f hgen
  · exact basis_0347_mem S f hgen
  · exact basis_0348_mem S f hgen
  · exact basis_0349_mem S f hgen
  · exact basis_0350_mem S f hgen
  · exact basis_0351_mem S f hgen
  · exact basis_0352_mem S f hgen
  · exact basis_0353_mem S f hgen
  · exact basis_0354_mem S f hgen
  · exact basis_0355_mem S f hgen
  · exact basis_0356_mem S f hgen
  · exact basis_0357_mem S f hgen
  · exact basis_0358_mem S f hgen
  · exact basis_0359_mem S f hgen
  · exact basis_0360_mem S f hgen
  · exact basis_0361_mem S f hgen
  · exact basis_0362_mem S f hgen
  · exact basis_0363_mem S f hgen
  · exact basis_0364_mem S f hgen
  · exact basis_0365_mem S f hgen
  · exact basis_0366_mem S f hgen
  · exact basis_0367_mem S f hgen
  · exact basis_0368_mem S f hgen
  · exact basis_0369_mem S f hgen
  · exact basis_0370_mem S f hgen
  · exact basis_0371_mem S f hgen
  · exact basis_0372_mem S f hgen
  · exact basis_0373_mem S f hgen
  · exact basis_0374_mem S f hgen
  · exact basis_0375_mem S f hgen
  · exact basis_0376_mem S f hgen
  · exact basis_0377_mem S f hgen
  · exact basis_0378_mem S f hgen
  · exact basis_0379_mem S f hgen
  · exact basis_0380_mem S f hgen
  · exact basis_0381_mem S f hgen
  · exact basis_0382_mem S f hgen
  · exact basis_0383_mem S f hgen

end
end RecognitionPhysics.Derivation.Foundation.NativeRetainedPauliCertificate
