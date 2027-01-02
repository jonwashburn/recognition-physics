import RecognitionPhysics.Derivation.Foundation.Pauli.Identity05Row00
import RecognitionPhysics.Derivation.Foundation.Pauli.Identity05Row01
import RecognitionPhysics.Derivation.Foundation.Pauli.Identity05Row02
import RecognitionPhysics.Derivation.Foundation.Pauli.Identity05Row03
import RecognitionPhysics.Derivation.Foundation.Pauli.Identity05Row04
import RecognitionPhysics.Derivation.Foundation.Pauli.Identity05Row05
import RecognitionPhysics.Derivation.Foundation.Pauli.Identity05Row06
import RecognitionPhysics.Derivation.Foundation.Pauli.Identity05Row07
import RecognitionPhysics.Derivation.Foundation.Pauli.Identity05Row08
import RecognitionPhysics.Derivation.Foundation.Pauli.Identity05Row09
import RecognitionPhysics.Derivation.Foundation.Pauli.Identity05Row10
import RecognitionPhysics.Derivation.Foundation.Pauli.Identity05Row11
import RecognitionPhysics.Derivation.Foundation.Pauli.Identity05Row12
import RecognitionPhysics.Derivation.Foundation.Pauli.Identity05Row13
import RecognitionPhysics.Derivation.Foundation.Pauli.Identity05Row14
import RecognitionPhysics.Derivation.Foundation.Pauli.Identity05Row15
import RecognitionPhysics.Derivation.Foundation.Pauli.Identity05Row16
import RecognitionPhysics.Derivation.Foundation.Pauli.Identity05Row17
import RecognitionPhysics.Derivation.Foundation.Pauli.Identity05Row18
import RecognitionPhysics.Derivation.Foundation.Pauli.Identity05Row19
import RecognitionPhysics.Derivation.Foundation.Pauli.Identity05Row20
import RecognitionPhysics.Derivation.Foundation.Pauli.Identity05Row21
import RecognitionPhysics.Derivation.Foundation.Pauli.Identity05Row22
import RecognitionPhysics.Derivation.Foundation.Pauli.Identity05Row23
import RecognitionPhysics.Derivation.Foundation.Pauli.Identity05Row24
import RecognitionPhysics.Derivation.Foundation.Pauli.Identity05Row25
import RecognitionPhysics.Derivation.Foundation.Pauli.Identity05Row26
import RecognitionPhysics.Derivation.Foundation.Pauli.Identity05Row27
import RecognitionPhysics.Derivation.Foundation.Pauli.Identity05Row28
import RecognitionPhysics.Derivation.Foundation.Pauli.Identity05Row29
import RecognitionPhysics.Derivation.Foundation.Pauli.Identity05Row30
import RecognitionPhysics.Derivation.Foundation.Pauli.Identity05Row31
import RecognitionPhysics.Derivation.Foundation.Pauli.Identity05Row32
import RecognitionPhysics.Derivation.Foundation.Pauli.Identity05Row33
import RecognitionPhysics.Derivation.Foundation.Pauli.Identity05Row34
import RecognitionPhysics.Derivation.Foundation.Pauli.Identity05Row35
import RecognitionPhysics.Derivation.Foundation.Pauli.Identity05Row36
import RecognitionPhysics.Derivation.Foundation.Pauli.Identity05Row37
import RecognitionPhysics.Derivation.Foundation.Pauli.Identity05Row38
import RecognitionPhysics.Derivation.Foundation.Pauli.Identity05Row39
import RecognitionPhysics.Derivation.Foundation.Pauli.Identity05Row40
import RecognitionPhysics.Derivation.Foundation.Pauli.Identity05Row41
import RecognitionPhysics.Derivation.Foundation.Pauli.Identity05Row42
import RecognitionPhysics.Derivation.Foundation.Pauli.Identity05Row43
import RecognitionPhysics.Derivation.Foundation.Pauli.Identity05Row44
import RecognitionPhysics.Derivation.Foundation.Pauli.Identity05Row45
import RecognitionPhysics.Derivation.Foundation.Pauli.Identity05Row46
import RecognitionPhysics.Derivation.Foundation.Pauli.Identity05Row47
import RecognitionPhysics.Derivation.Foundation.Pauli.Identity05Row48
import RecognitionPhysics.Derivation.Foundation.Pauli.Identity05Row49
import RecognitionPhysics.Derivation.Foundation.Pauli.Identity05Row50
import RecognitionPhysics.Derivation.Foundation.Pauli.Identity05Row51
import RecognitionPhysics.Derivation.Foundation.Pauli.Identity05Row52
import RecognitionPhysics.Derivation.Foundation.Pauli.Identity05Row53
import RecognitionPhysics.Derivation.Foundation.Pauli.Identity05Row54
import RecognitionPhysics.Derivation.Foundation.Pauli.Identity05Row55
import RecognitionPhysics.Derivation.Foundation.Pauli.Identity05Row56
import RecognitionPhysics.Derivation.Foundation.Pauli.Identity05Row57
import RecognitionPhysics.Derivation.Foundation.Pauli.Identity05Row58
import RecognitionPhysics.Derivation.Foundation.Pauli.Identity05Row59
import RecognitionPhysics.Derivation.Foundation.Pauli.Identity05Row60
import RecognitionPhysics.Derivation.Foundation.Pauli.Identity05Row61
import RecognitionPhysics.Derivation.Foundation.Pauli.Identity05Row62
import RecognitionPhysics.Derivation.Foundation.Pauli.Identity05Row63

namespace RecognitionPhysics.Derivation.Foundation.NativeRetainedPauliCertificate
theorem identity_residue_first_Z_checked :
    (192 : ℤ) • residue_first_Z =
      (terms_residue_first_Z.map (fun t => t.1 • basis t.2)).sum := by
  funext s i j
  fin_cases s <;> fin_cases i
  · exact identity_residue_first_Z_row_00 j
  · exact identity_residue_first_Z_row_01 j
  · exact identity_residue_first_Z_row_02 j
  · exact identity_residue_first_Z_row_03 j
  · exact identity_residue_first_Z_row_04 j
  · exact identity_residue_first_Z_row_05 j
  · exact identity_residue_first_Z_row_06 j
  · exact identity_residue_first_Z_row_07 j
  · exact identity_residue_first_Z_row_08 j
  · exact identity_residue_first_Z_row_09 j
  · exact identity_residue_first_Z_row_10 j
  · exact identity_residue_first_Z_row_11 j
  · exact identity_residue_first_Z_row_12 j
  · exact identity_residue_first_Z_row_13 j
  · exact identity_residue_first_Z_row_14 j
  · exact identity_residue_first_Z_row_15 j
  · exact identity_residue_first_Z_row_16 j
  · exact identity_residue_first_Z_row_17 j
  · exact identity_residue_first_Z_row_18 j
  · exact identity_residue_first_Z_row_19 j
  · exact identity_residue_first_Z_row_20 j
  · exact identity_residue_first_Z_row_21 j
  · exact identity_residue_first_Z_row_22 j
  · exact identity_residue_first_Z_row_23 j
  · exact identity_residue_first_Z_row_24 j
  · exact identity_residue_first_Z_row_25 j
  · exact identity_residue_first_Z_row_26 j
  · exact identity_residue_first_Z_row_27 j
  · exact identity_residue_first_Z_row_28 j
  · exact identity_residue_first_Z_row_29 j
  · exact identity_residue_first_Z_row_30 j
  · exact identity_residue_first_Z_row_31 j
  · exact identity_residue_first_Z_row_32 j
  · exact identity_residue_first_Z_row_33 j
  · exact identity_residue_first_Z_row_34 j
  · exact identity_residue_first_Z_row_35 j
  · exact identity_residue_first_Z_row_36 j
  · exact identity_residue_first_Z_row_37 j
  · exact identity_residue_first_Z_row_38 j
  · exact identity_residue_first_Z_row_39 j
  · exact identity_residue_first_Z_row_40 j
  · exact identity_residue_first_Z_row_41 j
  · exact identity_residue_first_Z_row_42 j
  · exact identity_residue_first_Z_row_43 j
  · exact identity_residue_first_Z_row_44 j
  · exact identity_residue_first_Z_row_45 j
  · exact identity_residue_first_Z_row_46 j
  · exact identity_residue_first_Z_row_47 j
  · exact identity_residue_first_Z_row_48 j
  · exact identity_residue_first_Z_row_49 j
  · exact identity_residue_first_Z_row_50 j
  · exact identity_residue_first_Z_row_51 j
  · exact identity_residue_first_Z_row_52 j
  · exact identity_residue_first_Z_row_53 j
  · exact identity_residue_first_Z_row_54 j
  · exact identity_residue_first_Z_row_55 j
  · exact identity_residue_first_Z_row_56 j
  · exact identity_residue_first_Z_row_57 j
  · exact identity_residue_first_Z_row_58 j
  · exact identity_residue_first_Z_row_59 j
  · exact identity_residue_first_Z_row_60 j
  · exact identity_residue_first_Z_row_61 j
  · exact identity_residue_first_Z_row_62 j
  · exact identity_residue_first_Z_row_63 j
end RecognitionPhysics.Derivation.Foundation.NativeRetainedPauliCertificate
