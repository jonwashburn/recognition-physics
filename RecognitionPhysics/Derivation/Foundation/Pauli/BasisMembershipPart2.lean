import RecognitionPhysics.Derivation.Foundation.Pauli.BasisMembershipPart1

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

theorem basis_0128_mem : f basis_0128 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0128 generator_00 basis_0121 (by decide) step_0128
  · exact hgen 0
  · exact basis_0121_mem S f hgen

theorem basis_0129_mem : f basis_0129 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0129 generator_07 basis_0121 (by decide) step_0129
  · exact hgen 7
  · exact basis_0121_mem S f hgen

theorem basis_0130_mem : f basis_0130 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0130 generator_00 basis_0122 (by decide) step_0130
  · exact hgen 0
  · exact basis_0122_mem S f hgen

theorem basis_0131_mem : f basis_0131 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0131 generator_00 basis_0123 (by decide) step_0131
  · exact hgen 0
  · exact basis_0123_mem S f hgen

theorem basis_0132_mem : f basis_0132 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0132 generator_01 basis_0128 (by decide) step_0132
  · exact hgen 1
  · exact basis_0128_mem S f hgen

theorem basis_0133_mem : f basis_0133 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0133 generator_02 basis_0128 (by decide) step_0133
  · exact hgen 2
  · exact basis_0128_mem S f hgen

theorem basis_0134_mem : f basis_0134 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0134 generator_00 basis_0129 (by decide) step_0134
  · exact hgen 0
  · exact basis_0129_mem S f hgen

theorem basis_0135_mem : f basis_0135 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0135 generator_01 basis_0130 (by decide) step_0135
  · exact hgen 1
  · exact basis_0130_mem S f hgen

theorem basis_0136_mem : f basis_0136 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0136 generator_01 basis_0131 (by decide) step_0136
  · exact hgen 1
  · exact basis_0131_mem S f hgen

theorem basis_0137_mem : f basis_0137 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0137 generator_00 basis_0132 (by decide) step_0137
  · exact hgen 0
  · exact basis_0132_mem S f hgen

theorem basis_0138_mem : f basis_0138 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0138 generator_01 basis_0132 (by decide) step_0138
  · exact hgen 1
  · exact basis_0132_mem S f hgen

theorem basis_0139_mem : f basis_0139 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0139 generator_07 basis_0137 (by decide) step_0139
  · exact hgen 7
  · exact basis_0137_mem S f hgen

theorem basis_0140_mem : f basis_0140 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0140 generator_08 basis_0000 (by decide) step_0140
  · exact hgen 8
  · exact basis_0000_mem S f

theorem basis_0141_mem : f basis_0141 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0141 generator_08 basis_0001 (by decide) step_0141
  · exact hgen 8
  · exact basis_0001_mem S f hgen

theorem basis_0142_mem : f basis_0142 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0142 generator_08 basis_0004 (by decide) step_0142
  · exact hgen 8
  · exact basis_0004_mem S f hgen

theorem basis_0143_mem : f basis_0143 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0143 generator_08 basis_0006 (by decide) step_0143
  · exact hgen 8
  · exact basis_0006_mem S f hgen

theorem basis_0144_mem : f basis_0144 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0144 generator_08 basis_0008 (by decide) step_0144
  · exact hgen 8
  · exact basis_0008_mem S f hgen

theorem basis_0145_mem : f basis_0145 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0145 generator_08 basis_0010 (by decide) step_0145
  · exact hgen 8
  · exact basis_0010_mem S f hgen

theorem basis_0146_mem : f basis_0146 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0146 generator_08 basis_0012 (by decide) step_0146
  · exact hgen 8
  · exact basis_0012_mem S f hgen

theorem basis_0147_mem : f basis_0147 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0147 generator_08 basis_0013 (by decide) step_0147
  · exact hgen 8
  · exact basis_0013_mem S f hgen

theorem basis_0148_mem : f basis_0148 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0148 generator_08 basis_0018 (by decide) step_0148
  · exact hgen 8
  · exact basis_0018_mem S f hgen

theorem basis_0149_mem : f basis_0149 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0149 generator_08 basis_0020 (by decide) step_0149
  · exact hgen 8
  · exact basis_0020_mem S f hgen

theorem basis_0150_mem : f basis_0150 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0150 generator_08 basis_0022 (by decide) step_0150
  · exact hgen 8
  · exact basis_0022_mem S f hgen

theorem basis_0151_mem : f basis_0151 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0151 generator_08 basis_0023 (by decide) step_0151
  · exact hgen 8
  · exact basis_0023_mem S f hgen

theorem basis_0152_mem : f basis_0152 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0152 generator_08 basis_0024 (by decide) step_0152
  · exact hgen 8
  · exact basis_0024_mem S f hgen

theorem basis_0153_mem : f basis_0153 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0153 generator_08 basis_0025 (by decide) step_0153
  · exact hgen 8
  · exact basis_0025_mem S f hgen

theorem basis_0154_mem : f basis_0154 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0154 generator_08 basis_0040 (by decide) step_0154
  · exact hgen 8
  · exact basis_0040_mem S f hgen

theorem basis_0155_mem : f basis_0155 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0155 generator_08 basis_0042 (by decide) step_0155
  · exact hgen 8
  · exact basis_0042_mem S f hgen

theorem basis_0156_mem : f basis_0156 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0156 generator_08 basis_0065 (by decide) step_0156
  · exact hgen 8
  · exact basis_0065_mem S f hgen

theorem basis_0157_mem : f basis_0157 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0157 generator_08 basis_0068 (by decide) step_0157
  · exact hgen 8
  · exact basis_0068_mem S f hgen

theorem basis_0158_mem : f basis_0158 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0158 generator_08 basis_0086 (by decide) step_0158
  · exact hgen 8
  · exact basis_0086_mem S f hgen

theorem basis_0159_mem : f basis_0159 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0159 generator_08 basis_0094 (by decide) step_0159
  · exact hgen 8
  · exact basis_0094_mem S f hgen

theorem basis_0160_mem : f basis_0160 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0160 generator_08 basis_0104 (by decide) step_0160
  · exact hgen 8
  · exact basis_0104_mem S f hgen

theorem basis_0161_mem : f basis_0161 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0161 generator_08 basis_0106 (by decide) step_0161
  · exact hgen 8
  · exact basis_0106_mem S f hgen

theorem basis_0162_mem : f basis_0162 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0162 generator_08 basis_0107 (by decide) step_0162
  · exact hgen 8
  · exact basis_0107_mem S f hgen

theorem basis_0163_mem : f basis_0163 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0163 generator_08 basis_0110 (by decide) step_0163
  · exact hgen 8
  · exact basis_0110_mem S f hgen

theorem basis_0164_mem : f basis_0164 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0164 generator_08 basis_0119 (by decide) step_0164
  · exact hgen 8
  · exact basis_0119_mem S f hgen

theorem basis_0165_mem : f basis_0165 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0165 generator_08 basis_0128 (by decide) step_0165
  · exact hgen 8
  · exact basis_0128_mem S f hgen

theorem basis_0166_mem : f basis_0166 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0166 generator_08 basis_0137 (by decide) step_0166
  · exact hgen 8
  · exact basis_0137_mem S f hgen

theorem basis_0167_mem : f basis_0167 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0167 generator_00 basis_0140 (by decide) step_0167
  · exact hgen 0
  · exact basis_0140_mem S f hgen

theorem basis_0168_mem : f basis_0168 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0168 generator_08 basis_0140 (by decide) step_0168
  · exact hgen 8
  · exact basis_0140_mem S f hgen

theorem basis_0169_mem : f basis_0169 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0169 generator_01 basis_0167 (by decide) step_0169
  · exact hgen 1
  · exact basis_0167_mem S f hgen

theorem basis_0170_mem : f basis_0170 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0170 generator_02 basis_0167 (by decide) step_0170
  · exact hgen 2
  · exact basis_0167_mem S f hgen

theorem basis_0171_mem : f basis_0171 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0171 generator_03 basis_0167 (by decide) step_0171
  · exact hgen 3
  · exact basis_0167_mem S f hgen

theorem basis_0172_mem : f basis_0172 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0172 generator_04 basis_0167 (by decide) step_0172
  · exact hgen 4
  · exact basis_0167_mem S f hgen

theorem basis_0173_mem : f basis_0173 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0173 generator_05 basis_0167 (by decide) step_0173
  · exact hgen 5
  · exact basis_0167_mem S f hgen

theorem basis_0174_mem : f basis_0174 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0174 generator_06 basis_0167 (by decide) step_0174
  · exact hgen 6
  · exact basis_0167_mem S f hgen

theorem basis_0175_mem : f basis_0175 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0175 generator_07 basis_0167 (by decide) step_0175
  · exact hgen 7
  · exact basis_0167_mem S f hgen

theorem basis_0176_mem : f basis_0176 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0176 generator_08 basis_0167 (by decide) step_0176
  · exact hgen 8
  · exact basis_0167_mem S f hgen

theorem basis_0177_mem : f basis_0177 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0177 generator_00 basis_0168 (by decide) step_0177
  · exact hgen 0
  · exact basis_0168_mem S f hgen

theorem basis_0178_mem : f basis_0178 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0178 generator_08 basis_0168 (by decide) step_0178
  · exact hgen 8
  · exact basis_0168_mem S f hgen

theorem basis_0179_mem : f basis_0179 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0179 generator_00 basis_0169 (by decide) step_0179
  · exact hgen 0
  · exact basis_0169_mem S f hgen

theorem basis_0180_mem : f basis_0180 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0180 generator_01 basis_0169 (by decide) step_0180
  · exact hgen 1
  · exact basis_0169_mem S f hgen

theorem basis_0181_mem : f basis_0181 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0181 generator_02 basis_0169 (by decide) step_0181
  · exact hgen 2
  · exact basis_0169_mem S f hgen

theorem basis_0182_mem : f basis_0182 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0182 generator_05 basis_0169 (by decide) step_0182
  · exact hgen 5
  · exact basis_0169_mem S f hgen

theorem basis_0183_mem : f basis_0183 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0183 generator_00 basis_0170 (by decide) step_0183
  · exact hgen 0
  · exact basis_0170_mem S f hgen

theorem basis_0184_mem : f basis_0184 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0184 generator_02 basis_0170 (by decide) step_0184
  · exact hgen 2
  · exact basis_0170_mem S f hgen

theorem basis_0185_mem : f basis_0185 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0185 generator_00 basis_0171 (by decide) step_0185
  · exact hgen 0
  · exact basis_0171_mem S f hgen

theorem basis_0186_mem : f basis_0186 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0186 generator_00 basis_0172 (by decide) step_0186
  · exact hgen 0
  · exact basis_0172_mem S f hgen

theorem basis_0187_mem : f basis_0187 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0187 generator_00 basis_0173 (by decide) step_0187
  · exact hgen 0
  · exact basis_0173_mem S f hgen

theorem basis_0188_mem : f basis_0188 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0188 generator_05 basis_0173 (by decide) step_0188
  · exact hgen 5
  · exact basis_0173_mem S f hgen

theorem basis_0189_mem : f basis_0189 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0189 generator_03 basis_0179 (by decide) step_0189
  · exact hgen 3
  · exact basis_0179_mem S f hgen

theorem basis_0190_mem : f basis_0190 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0190 generator_04 basis_0179 (by decide) step_0190
  · exact hgen 4
  · exact basis_0179_mem S f hgen

theorem basis_0191_mem : f basis_0191 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0191 generator_07 basis_0179 (by decide) step_0191
  · exact hgen 7
  · exact basis_0179_mem S f hgen


end

end RecognitionPhysics.Derivation.Foundation.NativeRetainedPauliCertificate
