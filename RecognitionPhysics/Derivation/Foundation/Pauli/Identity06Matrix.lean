import RecognitionPhysics.Derivation.Foundation.Pauli.Identity06Rows00
import RecognitionPhysics.Derivation.Foundation.Pauli.Identity06Rows01
import RecognitionPhysics.Derivation.Foundation.Pauli.Identity06Rows02
import RecognitionPhysics.Derivation.Foundation.Pauli.Identity06Rows03
import RecognitionPhysics.Derivation.Foundation.Pauli.Identity06Rows04
import RecognitionPhysics.Derivation.Foundation.Pauli.Identity06Rows05
import RecognitionPhysics.Derivation.Foundation.Pauli.Identity06Rows06
import RecognitionPhysics.Derivation.Foundation.Pauli.Identity06Rows07
import RecognitionPhysics.Derivation.Foundation.Pauli.Identity06Rows08
import RecognitionPhysics.Derivation.Foundation.Pauli.Identity06Rows09
import RecognitionPhysics.Derivation.Foundation.Pauli.Identity06Rows10
import RecognitionPhysics.Derivation.Foundation.Pauli.Identity06Rows11
import RecognitionPhysics.Derivation.Foundation.Pauli.Identity06Rows12
import RecognitionPhysics.Derivation.Foundation.Pauli.Identity06Rows13
import RecognitionPhysics.Derivation.Foundation.Pauli.Identity06Rows14
import RecognitionPhysics.Derivation.Foundation.Pauli.Identity06Rows15

namespace RecognitionPhysics.Derivation.Foundation.NativeRetainedPauliCertificate
theorem identity_residue_second_X_checked : (24 : ℤ) • residue_second_X =
    (terms_residue_second_X.map (fun t => t.1 • basis t.2)).sum := by
  funext s i j
  fin_cases s <;> fin_cases i
  · exact identity_residue_second_X_row_00 j
  · exact identity_residue_second_X_row_01 j
  · exact identity_residue_second_X_row_02 j
  · exact identity_residue_second_X_row_03 j
  · exact identity_residue_second_X_row_04 j
  · exact identity_residue_second_X_row_05 j
  · exact identity_residue_second_X_row_06 j
  · exact identity_residue_second_X_row_07 j
  · exact identity_residue_second_X_row_08 j
  · exact identity_residue_second_X_row_09 j
  · exact identity_residue_second_X_row_10 j
  · exact identity_residue_second_X_row_11 j
  · exact identity_residue_second_X_row_12 j
  · exact identity_residue_second_X_row_13 j
  · exact identity_residue_second_X_row_14 j
  · exact identity_residue_second_X_row_15 j
  · exact identity_residue_second_X_row_16 j
  · exact identity_residue_second_X_row_17 j
  · exact identity_residue_second_X_row_18 j
  · exact identity_residue_second_X_row_19 j
  · exact identity_residue_second_X_row_20 j
  · exact identity_residue_second_X_row_21 j
  · exact identity_residue_second_X_row_22 j
  · exact identity_residue_second_X_row_23 j
  · exact identity_residue_second_X_row_24 j
  · exact identity_residue_second_X_row_25 j
  · exact identity_residue_second_X_row_26 j
  · exact identity_residue_second_X_row_27 j
  · exact identity_residue_second_X_row_28 j
  · exact identity_residue_second_X_row_29 j
  · exact identity_residue_second_X_row_30 j
  · exact identity_residue_second_X_row_31 j
  · exact identity_residue_second_X_row_32 j
  · exact identity_residue_second_X_row_33 j
  · exact identity_residue_second_X_row_34 j
  · exact identity_residue_second_X_row_35 j
  · exact identity_residue_second_X_row_36 j
  · exact identity_residue_second_X_row_37 j
  · exact identity_residue_second_X_row_38 j
  · exact identity_residue_second_X_row_39 j
  · exact identity_residue_second_X_row_40 j
  · exact identity_residue_second_X_row_41 j
  · exact identity_residue_second_X_row_42 j
  · exact identity_residue_second_X_row_43 j
  · exact identity_residue_second_X_row_44 j
  · exact identity_residue_second_X_row_45 j
  · exact identity_residue_second_X_row_46 j
  · exact identity_residue_second_X_row_47 j
  · exact identity_residue_second_X_row_48 j
  · exact identity_residue_second_X_row_49 j
  · exact identity_residue_second_X_row_50 j
  · exact identity_residue_second_X_row_51 j
  · exact identity_residue_second_X_row_52 j
  · exact identity_residue_second_X_row_53 j
  · exact identity_residue_second_X_row_54 j
  · exact identity_residue_second_X_row_55 j
  · exact identity_residue_second_X_row_56 j
  · exact identity_residue_second_X_row_57 j
  · exact identity_residue_second_X_row_58 j
  · exact identity_residue_second_X_row_59 j
  · exact identity_residue_second_X_row_60 j
  · exact identity_residue_second_X_row_61 j
  · exact identity_residue_second_X_row_62 j
  · exact identity_residue_second_X_row_63 j
end RecognitionPhysics.Derivation.Foundation.NativeRetainedPauliCertificate
