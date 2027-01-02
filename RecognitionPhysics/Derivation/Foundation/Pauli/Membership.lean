import RecognitionPhysics.Derivation.Foundation.Pauli.BasisMembership
import RecognitionPhysics.Derivation.Foundation.Pauli.Identities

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

theorem occupation_first_X_mem : f occupation_first_X ∈ S :=
  integer_list_certificate_mem S f basis terms_occupation_first_X 24 occupation_first_X
    (basis_mem S f hgen) (by decide) identity_occupation_first_X

theorem occupation_first_Z_mem : f occupation_first_Z ∈ S :=
  integer_list_certificate_mem S f basis terms_occupation_first_Z 12 occupation_first_Z
    (basis_mem S f hgen) (by decide) identity_occupation_first_Z

theorem occupation_second_X_mem : f occupation_second_X ∈ S :=
  integer_list_certificate_mem S f basis terms_occupation_second_X 24 occupation_second_X
    (basis_mem S f hgen) (by decide) identity_occupation_second_X

theorem occupation_second_Z_mem : f occupation_second_Z ∈ S :=
  integer_list_certificate_mem S f basis terms_occupation_second_Z 12 occupation_second_Z
    (basis_mem S f hgen) (by decide) identity_occupation_second_Z

theorem residue_first_X_mem : f residue_first_X ∈ S :=
  integer_list_certificate_mem S f basis terms_residue_first_X 24 residue_first_X
    (basis_mem S f hgen) (by decide) identity_residue_first_X

theorem residue_first_Z_mem : f residue_first_Z ∈ S :=
  integer_list_certificate_mem S f basis terms_residue_first_Z 192 residue_first_Z
    (basis_mem S f hgen) (by decide) identity_residue_first_Z

theorem residue_second_X_mem : f residue_second_X ∈ S :=
  integer_list_certificate_mem S f basis terms_residue_second_X 24 residue_second_X
    (basis_mem S f hgen) (by decide) identity_residue_second_X

theorem residue_second_Z_mem : f residue_second_Z ∈ S :=
  integer_list_certificate_mem S f basis terms_residue_second_Z 192 residue_second_Z
    (basis_mem S f hgen) (by decide) identity_residue_second_Z

theorem central_first_mem : f central_first ∈ S :=
  integer_list_certificate_mem S f basis terms_central_first 6 central_first
    (basis_mem S f hgen) (by decide) identity_central_first

theorem central_second_mem : f central_second ∈ S :=
  integer_list_certificate_mem S f basis terms_central_second 24 central_second
    (basis_mem S f hgen) (by decide) identity_central_second

end

end RecognitionPhysics.Derivation.Foundation.NativeRetainedPauliCertificate
