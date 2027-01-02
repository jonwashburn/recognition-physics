import RecognitionPhysics.Derivation.Foundation.Pauli.Identity05EntryChunked
import RecognitionPhysics.Derivation.Foundation.Pauli.Identity05Row00Col01
import RecognitionPhysics.Derivation.Foundation.Pauli.Identity05Row00Col02
import RecognitionPhysics.Derivation.Foundation.Pauli.Identity05Row00Col03
import RecognitionPhysics.Derivation.Foundation.Pauli.Identity05Row00Col04
import RecognitionPhysics.Derivation.Foundation.Pauli.Identity05Row00Col05
import RecognitionPhysics.Derivation.Foundation.Pauli.Identity05Row00Col06
import RecognitionPhysics.Derivation.Foundation.Pauli.Identity05Row00Col07
import RecognitionPhysics.Derivation.Foundation.Pauli.Identity05Row00Col08
import RecognitionPhysics.Derivation.Foundation.Pauli.Identity05Row00Col09
import RecognitionPhysics.Derivation.Foundation.Pauli.Identity05Row00Col10
import RecognitionPhysics.Derivation.Foundation.Pauli.Identity05Row00Col11
import RecognitionPhysics.Derivation.Foundation.Pauli.Identity05Row00Col12
import RecognitionPhysics.Derivation.Foundation.Pauli.Identity05Row00Col13
import RecognitionPhysics.Derivation.Foundation.Pauli.Identity05Row00Col14
import RecognitionPhysics.Derivation.Foundation.Pauli.Identity05Row00Col15

namespace RecognitionPhysics.Derivation.Foundation.NativeRetainedPauliCertificate
theorem identity_residue_first_Z_row_00 : ∀ j : Fin 16,
    ((192 : ℤ) • residue_first_Z) 0 0 j =
    ((terms_residue_first_Z.map (fun t => t.1 • basis t.2)).sum) 0 0 j := by
  intro j
  fin_cases j
  · exact identity_residue_first_Z_entry_chunked
  · exact identity_residue_first_Z_s0_r0_c01
  · exact identity_residue_first_Z_s0_r0_c02
  · exact identity_residue_first_Z_s0_r0_c03
  · exact identity_residue_first_Z_s0_r0_c04
  · exact identity_residue_first_Z_s0_r0_c05
  · exact identity_residue_first_Z_s0_r0_c06
  · exact identity_residue_first_Z_s0_r0_c07
  · exact identity_residue_first_Z_s0_r0_c08
  · exact identity_residue_first_Z_s0_r0_c09
  · exact identity_residue_first_Z_s0_r0_c10
  · exact identity_residue_first_Z_s0_r0_c11
  · exact identity_residue_first_Z_s0_r0_c12
  · exact identity_residue_first_Z_s0_r0_c13
  · exact identity_residue_first_Z_s0_r0_c14
  · exact identity_residue_first_Z_s0_r0_c15
end RecognitionPhysics.Derivation.Foundation.NativeRetainedPauliCertificate
