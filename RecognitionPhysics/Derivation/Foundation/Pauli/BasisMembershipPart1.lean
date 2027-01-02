import RecognitionPhysics.Derivation.Foundation.Pauli.BasisMembershipPart0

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

theorem basis_0064_mem : f basis_0064 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0064 generator_02 basis_0048 (by decide) step_0064
  · exact hgen 2
  · exact basis_0048_mem S f hgen

theorem basis_0065_mem : f basis_0065 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0065 generator_00 basis_0052 (by decide) step_0065
  · exact hgen 0
  · exact basis_0052_mem S f hgen

theorem basis_0066_mem : f basis_0066 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0066 generator_01 basis_0052 (by decide) step_0066
  · exact hgen 1
  · exact basis_0052_mem S f hgen

theorem basis_0067_mem : f basis_0067 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0067 generator_02 basis_0052 (by decide) step_0067
  · exact hgen 2
  · exact basis_0052_mem S f hgen

theorem basis_0068_mem : f basis_0068 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0068 generator_00 basis_0053 (by decide) step_0068
  · exact hgen 0
  · exact basis_0053_mem S f hgen

theorem basis_0069_mem : f basis_0069 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0069 generator_02 basis_0053 (by decide) step_0069
  · exact hgen 2
  · exact basis_0053_mem S f hgen

theorem basis_0070_mem : f basis_0070 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0070 generator_01 basis_0054 (by decide) step_0070
  · exact hgen 1
  · exact basis_0054_mem S f hgen

theorem basis_0071_mem : f basis_0071 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0071 generator_00 basis_0055 (by decide) step_0071
  · exact hgen 0
  · exact basis_0055_mem S f hgen

theorem basis_0072_mem : f basis_0072 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0072 generator_03 basis_0065 (by decide) step_0072
  · exact hgen 3
  · exact basis_0065_mem S f hgen

theorem basis_0073_mem : f basis_0073 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0073 generator_00 basis_0066 (by decide) step_0073
  · exact hgen 0
  · exact basis_0066_mem S f hgen

theorem basis_0074_mem : f basis_0074 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0074 generator_00 basis_0067 (by decide) step_0074
  · exact hgen 0
  · exact basis_0067_mem S f hgen

theorem basis_0075_mem : f basis_0075 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0075 generator_03 basis_0068 (by decide) step_0075
  · exact hgen 3
  · exact basis_0068_mem S f hgen

theorem basis_0076_mem : f basis_0076 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0076 generator_00 basis_0069 (by decide) step_0076
  · exact hgen 0
  · exact basis_0069_mem S f hgen

theorem basis_0077_mem : f basis_0077 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0077 generator_03 basis_0072 (by decide) step_0077
  · exact hgen 3
  · exact basis_0072_mem S f hgen

theorem basis_0078_mem : f basis_0078 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0078 generator_03 basis_0074 (by decide) step_0078
  · exact hgen 3
  · exact basis_0074_mem S f hgen

theorem basis_0079_mem : f basis_0079 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0079 generator_03 basis_0075 (by decide) step_0079
  · exact hgen 3
  · exact basis_0075_mem S f hgen

theorem basis_0080_mem : f basis_0080 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0080 generator_04 basis_0000 (by decide) step_0080
  · exact hgen 4
  · exact basis_0000_mem S f

theorem basis_0081_mem : f basis_0081 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0081 generator_04 basis_0001 (by decide) step_0081
  · exact hgen 4
  · exact basis_0001_mem S f hgen

theorem basis_0082_mem : f basis_0082 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0082 generator_04 basis_0004 (by decide) step_0082
  · exact hgen 4
  · exact basis_0004_mem S f hgen

theorem basis_0083_mem : f basis_0083 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0083 generator_04 basis_0006 (by decide) step_0083
  · exact hgen 4
  · exact basis_0006_mem S f hgen

theorem basis_0084_mem : f basis_0084 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0084 generator_04 basis_0008 (by decide) step_0084
  · exact hgen 4
  · exact basis_0008_mem S f hgen

theorem basis_0085_mem : f basis_0085 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0085 generator_04 basis_0010 (by decide) step_0085
  · exact hgen 4
  · exact basis_0010_mem S f hgen

theorem basis_0086_mem : f basis_0086 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0086 generator_00 basis_0080 (by decide) step_0086
  · exact hgen 0
  · exact basis_0080_mem S f hgen

theorem basis_0087_mem : f basis_0087 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0087 generator_04 basis_0080 (by decide) step_0087
  · exact hgen 4
  · exact basis_0080_mem S f hgen

theorem basis_0088_mem : f basis_0088 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0088 generator_00 basis_0081 (by decide) step_0088
  · exact hgen 0
  · exact basis_0081_mem S f hgen

theorem basis_0089_mem : f basis_0089 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0089 generator_00 basis_0082 (by decide) step_0089
  · exact hgen 0
  · exact basis_0082_mem S f hgen

theorem basis_0090_mem : f basis_0090 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0090 generator_01 basis_0086 (by decide) step_0090
  · exact hgen 1
  · exact basis_0086_mem S f hgen

theorem basis_0091_mem : f basis_0091 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0091 generator_00 basis_0087 (by decide) step_0091
  · exact hgen 0
  · exact basis_0087_mem S f hgen

theorem basis_0092_mem : f basis_0092 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0092 generator_01 basis_0088 (by decide) step_0092
  · exact hgen 1
  · exact basis_0088_mem S f hgen

theorem basis_0093_mem : f basis_0093 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0093 generator_01 basis_0089 (by decide) step_0093
  · exact hgen 1
  · exact basis_0089_mem S f hgen

theorem basis_0094_mem : f basis_0094 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0094 generator_00 basis_0090 (by decide) step_0094
  · exact hgen 0
  · exact basis_0090_mem S f hgen

theorem basis_0095_mem : f basis_0095 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0095 generator_01 basis_0090 (by decide) step_0095
  · exact hgen 1
  · exact basis_0090_mem S f hgen

theorem basis_0096_mem : f basis_0096 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0096 generator_04 basis_0094 (by decide) step_0096
  · exact hgen 4
  · exact basis_0094_mem S f hgen

theorem basis_0097_mem : f basis_0097 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0097 generator_05 basis_0000 (by decide) step_0097
  · exact hgen 5
  · exact basis_0000_mem S f

theorem basis_0098_mem : f basis_0098 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0098 generator_05 basis_0001 (by decide) step_0098
  · exact hgen 5
  · exact basis_0001_mem S f hgen

theorem basis_0099_mem : f basis_0099 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0099 generator_05 basis_0040 (by decide) step_0099
  · exact hgen 5
  · exact basis_0040_mem S f hgen

theorem basis_0100_mem : f basis_0100 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0100 generator_05 basis_0042 (by decide) step_0100
  · exact hgen 5
  · exact basis_0042_mem S f hgen

theorem basis_0101_mem : f basis_0101 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0101 generator_05 basis_0054 (by decide) step_0101
  · exact hgen 5
  · exact basis_0054_mem S f hgen

theorem basis_0102_mem : f basis_0102 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0102 generator_05 basis_0058 (by decide) step_0102
  · exact hgen 5
  · exact basis_0058_mem S f hgen

theorem basis_0103_mem : f basis_0103 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0103 generator_05 basis_0086 (by decide) step_0103
  · exact hgen 5
  · exact basis_0086_mem S f hgen

theorem basis_0104_mem : f basis_0104 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0104 generator_00 basis_0097 (by decide) step_0104
  · exact hgen 0
  · exact basis_0097_mem S f hgen

theorem basis_0105_mem : f basis_0105 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0105 generator_05 basis_0097 (by decide) step_0105
  · exact hgen 5
  · exact basis_0097_mem S f hgen

theorem basis_0106_mem : f basis_0106 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0106 generator_00 basis_0098 (by decide) step_0106
  · exact hgen 0
  · exact basis_0098_mem S f hgen

theorem basis_0107_mem : f basis_0107 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0107 generator_00 basis_0099 (by decide) step_0107
  · exact hgen 0
  · exact basis_0099_mem S f hgen

theorem basis_0108_mem : f basis_0108 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0108 generator_03 basis_0104 (by decide) step_0108
  · exact hgen 3
  · exact basis_0104_mem S f hgen

theorem basis_0109_mem : f basis_0109 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0109 generator_04 basis_0104 (by decide) step_0109
  · exact hgen 4
  · exact basis_0104_mem S f hgen

theorem basis_0110_mem : f basis_0110 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0110 generator_00 basis_0105 (by decide) step_0110
  · exact hgen 0
  · exact basis_0105_mem S f hgen

theorem basis_0111_mem : f basis_0111 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0111 generator_03 basis_0106 (by decide) step_0111
  · exact hgen 3
  · exact basis_0106_mem S f hgen

theorem basis_0112_mem : f basis_0112 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0112 generator_03 basis_0107 (by decide) step_0112
  · exact hgen 3
  · exact basis_0107_mem S f hgen

theorem basis_0113_mem : f basis_0113 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0113 generator_00 basis_0108 (by decide) step_0113
  · exact hgen 0
  · exact basis_0108_mem S f hgen

theorem basis_0114_mem : f basis_0114 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0114 generator_03 basis_0108 (by decide) step_0114
  · exact hgen 3
  · exact basis_0108_mem S f hgen

theorem basis_0115_mem : f basis_0115 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0115 generator_05 basis_0113 (by decide) step_0115
  · exact hgen 5
  · exact basis_0113_mem S f hgen

theorem basis_0116_mem : f basis_0116 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0116 generator_06 basis_0000 (by decide) step_0116
  · exact hgen 6
  · exact basis_0000_mem S f

theorem basis_0117_mem : f basis_0117 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0117 generator_06 basis_0001 (by decide) step_0117
  · exact hgen 6
  · exact basis_0001_mem S f hgen

theorem basis_0118_mem : f basis_0118 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0118 generator_06 basis_0040 (by decide) step_0118
  · exact hgen 6
  · exact basis_0040_mem S f hgen

theorem basis_0119_mem : f basis_0119 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0119 generator_00 basis_0116 (by decide) step_0119
  · exact hgen 0
  · exact basis_0116_mem S f hgen

theorem basis_0120_mem : f basis_0120 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0120 generator_03 basis_0119 (by decide) step_0120
  · exact hgen 3
  · exact basis_0119_mem S f hgen

theorem basis_0121_mem : f basis_0121 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0121 generator_07 basis_0000 (by decide) step_0121
  · exact hgen 7
  · exact basis_0000_mem S f

theorem basis_0122_mem : f basis_0122 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0122 generator_07 basis_0001 (by decide) step_0122
  · exact hgen 7
  · exact basis_0001_mem S f hgen

theorem basis_0123_mem : f basis_0123 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0123 generator_07 basis_0004 (by decide) step_0123
  · exact hgen 7
  · exact basis_0004_mem S f hgen

theorem basis_0124_mem : f basis_0124 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0124 generator_07 basis_0006 (by decide) step_0124
  · exact hgen 7
  · exact basis_0006_mem S f hgen

theorem basis_0125_mem : f basis_0125 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0125 generator_07 basis_0008 (by decide) step_0125
  · exact hgen 7
  · exact basis_0008_mem S f hgen

theorem basis_0126_mem : f basis_0126 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0126 generator_07 basis_0010 (by decide) step_0126
  · exact hgen 7
  · exact basis_0010_mem S f hgen

theorem basis_0127_mem : f basis_0127 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0127 generator_07 basis_0018 (by decide) step_0127
  · exact hgen 7
  · exact basis_0018_mem S f hgen


end

end RecognitionPhysics.Derivation.Foundation.NativeRetainedPauliCertificate
