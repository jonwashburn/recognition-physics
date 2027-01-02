import RecognitionPhysics.Derivation.Foundation.Pauli.Identity09Rows00
import RecognitionPhysics.Derivation.Foundation.Pauli.Identity09Rows01
import RecognitionPhysics.Derivation.Foundation.Pauli.Identity09Rows02
import RecognitionPhysics.Derivation.Foundation.Pauli.Identity09Rows03
import RecognitionPhysics.Derivation.Foundation.Pauli.Identity09Rows04
import RecognitionPhysics.Derivation.Foundation.Pauli.Identity09Rows05
import RecognitionPhysics.Derivation.Foundation.Pauli.Identity09Rows06
import RecognitionPhysics.Derivation.Foundation.Pauli.Identity09Rows07
import RecognitionPhysics.Derivation.Foundation.Pauli.Identity09Rows08
import RecognitionPhysics.Derivation.Foundation.Pauli.Identity09Rows09
import RecognitionPhysics.Derivation.Foundation.Pauli.Identity09Rows10
import RecognitionPhysics.Derivation.Foundation.Pauli.Identity09Rows11
import RecognitionPhysics.Derivation.Foundation.Pauli.Identity09Rows12
import RecognitionPhysics.Derivation.Foundation.Pauli.Identity09Rows13
import RecognitionPhysics.Derivation.Foundation.Pauli.Identity09Rows14
import RecognitionPhysics.Derivation.Foundation.Pauli.Identity09Rows15

namespace RecognitionPhysics.Derivation.Foundation.NativeRetainedPauliCertificate
theorem identity_central_second_checked : (24 : ℤ) • central_second =
    (terms_central_second.map (fun t => t.1 • basis t.2)).sum := by
  funext s i j
  fin_cases s <;> fin_cases i
  · exact identity_central_second_row_00 j
  · exact identity_central_second_row_01 j
  · exact identity_central_second_row_02 j
  · exact identity_central_second_row_03 j
  · exact identity_central_second_row_04 j
  · exact identity_central_second_row_05 j
  · exact identity_central_second_row_06 j
  · exact identity_central_second_row_07 j
  · exact identity_central_second_row_08 j
  · exact identity_central_second_row_09 j
  · exact identity_central_second_row_10 j
  · exact identity_central_second_row_11 j
  · exact identity_central_second_row_12 j
  · exact identity_central_second_row_13 j
  · exact identity_central_second_row_14 j
  · exact identity_central_second_row_15 j
  · exact identity_central_second_row_16 j
  · exact identity_central_second_row_17 j
  · exact identity_central_second_row_18 j
  · exact identity_central_second_row_19 j
  · exact identity_central_second_row_20 j
  · exact identity_central_second_row_21 j
  · exact identity_central_second_row_22 j
  · exact identity_central_second_row_23 j
  · exact identity_central_second_row_24 j
  · exact identity_central_second_row_25 j
  · exact identity_central_second_row_26 j
  · exact identity_central_second_row_27 j
  · exact identity_central_second_row_28 j
  · exact identity_central_second_row_29 j
  · exact identity_central_second_row_30 j
  · exact identity_central_second_row_31 j
  · exact identity_central_second_row_32 j
  · exact identity_central_second_row_33 j
  · exact identity_central_second_row_34 j
  · exact identity_central_second_row_35 j
  · exact identity_central_second_row_36 j
  · exact identity_central_second_row_37 j
  · exact identity_central_second_row_38 j
  · exact identity_central_second_row_39 j
  · exact identity_central_second_row_40 j
  · exact identity_central_second_row_41 j
  · exact identity_central_second_row_42 j
  · exact identity_central_second_row_43 j
  · exact identity_central_second_row_44 j
  · exact identity_central_second_row_45 j
  · exact identity_central_second_row_46 j
  · exact identity_central_second_row_47 j
  · exact identity_central_second_row_48 j
  · exact identity_central_second_row_49 j
  · exact identity_central_second_row_50 j
  · exact identity_central_second_row_51 j
  · exact identity_central_second_row_52 j
  · exact identity_central_second_row_53 j
  · exact identity_central_second_row_54 j
  · exact identity_central_second_row_55 j
  · exact identity_central_second_row_56 j
  · exact identity_central_second_row_57 j
  · exact identity_central_second_row_58 j
  · exact identity_central_second_row_59 j
  · exact identity_central_second_row_60 j
  · exact identity_central_second_row_61 j
  · exact identity_central_second_row_62 j
  · exact identity_central_second_row_63 j
end RecognitionPhysics.Derivation.Foundation.NativeRetainedPauliCertificate
