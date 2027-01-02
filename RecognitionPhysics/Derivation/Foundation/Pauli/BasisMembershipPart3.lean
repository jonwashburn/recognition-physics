import RecognitionPhysics.Derivation.Foundation.Pauli.BasisMembershipPart2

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

theorem basis_0192_mem : f basis_0192 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0192 generator_08 basis_0179 (by decide) step_0192
  · exact hgen 8
  · exact basis_0179_mem S f hgen

theorem basis_0193_mem : f basis_0193 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0193 generator_00 basis_0180 (by decide) step_0193
  · exact hgen 0
  · exact basis_0180_mem S f hgen

theorem basis_0194_mem : f basis_0194 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0194 generator_00 basis_0181 (by decide) step_0194
  · exact hgen 0
  · exact basis_0181_mem S f hgen

theorem basis_0195_mem : f basis_0195 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0195 generator_03 basis_0183 (by decide) step_0195
  · exact hgen 3
  · exact basis_0183_mem S f hgen

theorem basis_0196_mem : f basis_0196 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0196 generator_08 basis_0183 (by decide) step_0196
  · exact hgen 8
  · exact basis_0183_mem S f hgen

theorem basis_0197_mem : f basis_0197 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0197 generator_08 basis_0186 (by decide) step_0197
  · exact hgen 8
  · exact basis_0186_mem S f hgen

theorem basis_0198_mem : f basis_0198 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0198 generator_03 basis_0187 (by decide) step_0198
  · exact hgen 3
  · exact basis_0187_mem S f hgen

theorem basis_0199_mem : f basis_0199 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0199 generator_08 basis_0187 (by decide) step_0199
  · exact hgen 8
  · exact basis_0187_mem S f hgen

theorem basis_0200_mem : f basis_0200 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0200 generator_08 basis_0192 (by decide) step_0200
  · exact hgen 8
  · exact basis_0192_mem S f hgen

theorem basis_0201_mem : f basis_0201 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0201 generator_08 basis_0194 (by decide) step_0201
  · exact hgen 8
  · exact basis_0194_mem S f hgen

theorem basis_0202_mem : f basis_0202 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0202 generator_09 basis_0000 (by decide) step_0202
  · exact hgen 9
  · exact basis_0000_mem S f

theorem basis_0203_mem : f basis_0203 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0203 generator_09 basis_0001 (by decide) step_0203
  · exact hgen 9
  · exact basis_0001_mem S f hgen

theorem basis_0204_mem : f basis_0204 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0204 generator_09 basis_0004 (by decide) step_0204
  · exact hgen 9
  · exact basis_0004_mem S f hgen

theorem basis_0205_mem : f basis_0205 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0205 generator_09 basis_0006 (by decide) step_0205
  · exact hgen 9
  · exact basis_0006_mem S f hgen

theorem basis_0206_mem : f basis_0206 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0206 generator_09 basis_0008 (by decide) step_0206
  · exact hgen 9
  · exact basis_0008_mem S f hgen

theorem basis_0207_mem : f basis_0207 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0207 generator_09 basis_0010 (by decide) step_0207
  · exact hgen 9
  · exact basis_0010_mem S f hgen

theorem basis_0208_mem : f basis_0208 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0208 generator_09 basis_0040 (by decide) step_0208
  · exact hgen 9
  · exact basis_0040_mem S f hgen

theorem basis_0209_mem : f basis_0209 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0209 generator_09 basis_0065 (by decide) step_0209
  · exact hgen 9
  · exact basis_0065_mem S f hgen

theorem basis_0210_mem : f basis_0210 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0210 generator_09 basis_0104 (by decide) step_0210
  · exact hgen 9
  · exact basis_0104_mem S f hgen

theorem basis_0211_mem : f basis_0211 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0211 generator_09 basis_0128 (by decide) step_0211
  · exact hgen 9
  · exact basis_0128_mem S f hgen

theorem basis_0212_mem : f basis_0212 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0212 generator_00 basis_0202 (by decide) step_0212
  · exact hgen 0
  · exact basis_0202_mem S f hgen

theorem basis_0213_mem : f basis_0213 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0213 generator_09 basis_0202 (by decide) step_0213
  · exact hgen 9
  · exact basis_0202_mem S f hgen

theorem basis_0214_mem : f basis_0214 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0214 generator_01 basis_0212 (by decide) step_0214
  · exact hgen 1
  · exact basis_0212_mem S f hgen

theorem basis_0215_mem : f basis_0215 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0215 generator_03 basis_0212 (by decide) step_0215
  · exact hgen 3
  · exact basis_0212_mem S f hgen

theorem basis_0216_mem : f basis_0216 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0216 generator_05 basis_0212 (by decide) step_0216
  · exact hgen 5
  · exact basis_0212_mem S f hgen

theorem basis_0217_mem : f basis_0217 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0217 generator_07 basis_0212 (by decide) step_0217
  · exact hgen 7
  · exact basis_0212_mem S f hgen

theorem basis_0218_mem : f basis_0218 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0218 generator_00 basis_0213 (by decide) step_0218
  · exact hgen 0
  · exact basis_0213_mem S f hgen

theorem basis_0219_mem : f basis_0219 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0219 generator_00 basis_0214 (by decide) step_0219
  · exact hgen 0
  · exact basis_0214_mem S f hgen

theorem basis_0220_mem : f basis_0220 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0220 generator_01 basis_0214 (by decide) step_0220
  · exact hgen 1
  · exact basis_0214_mem S f hgen

theorem basis_0221_mem : f basis_0221 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0221 generator_03 basis_0219 (by decide) step_0221
  · exact hgen 3
  · exact basis_0219_mem S f hgen

theorem basis_0222_mem : f basis_0222 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0222 generator_09 basis_0219 (by decide) step_0222
  · exact hgen 9
  · exact basis_0219_mem S f hgen

theorem basis_0223_mem : f basis_0223 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0223 generator_10 basis_0000 (by decide) step_0223
  · exact hgen 10
  · exact basis_0000_mem S f

theorem basis_0224_mem : f basis_0224 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0224 generator_10 basis_0001 (by decide) step_0224
  · exact hgen 10
  · exact basis_0001_mem S f hgen

theorem basis_0225_mem : f basis_0225 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0225 generator_10 basis_0004 (by decide) step_0225
  · exact hgen 10
  · exact basis_0004_mem S f hgen

theorem basis_0226_mem : f basis_0226 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0226 generator_10 basis_0006 (by decide) step_0226
  · exact hgen 10
  · exact basis_0006_mem S f hgen

theorem basis_0227_mem : f basis_0227 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0227 generator_10 basis_0018 (by decide) step_0227
  · exact hgen 10
  · exact basis_0018_mem S f hgen

theorem basis_0228_mem : f basis_0228 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0228 generator_10 basis_0040 (by decide) step_0228
  · exact hgen 10
  · exact basis_0040_mem S f hgen

theorem basis_0229_mem : f basis_0229 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0229 generator_10 basis_0042 (by decide) step_0229
  · exact hgen 10
  · exact basis_0042_mem S f hgen

theorem basis_0230_mem : f basis_0230 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0230 generator_10 basis_0044 (by decide) step_0230
  · exact hgen 10
  · exact basis_0044_mem S f hgen

theorem basis_0231_mem : f basis_0231 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0231 generator_10 basis_0054 (by decide) step_0231
  · exact hgen 10
  · exact basis_0054_mem S f hgen

theorem basis_0232_mem : f basis_0232 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0232 generator_10 basis_0086 (by decide) step_0232
  · exact hgen 10
  · exact basis_0086_mem S f hgen

theorem basis_0233_mem : f basis_0233 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0233 generator_00 basis_0223 (by decide) step_0233
  · exact hgen 0
  · exact basis_0223_mem S f hgen

theorem basis_0234_mem : f basis_0234 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0234 generator_10 basis_0223 (by decide) step_0234
  · exact hgen 10
  · exact basis_0223_mem S f hgen

theorem basis_0235_mem : f basis_0235 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0235 generator_01 basis_0233 (by decide) step_0235
  · exact hgen 1
  · exact basis_0233_mem S f hgen

theorem basis_0236_mem : f basis_0236 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0236 generator_02 basis_0233 (by decide) step_0236
  · exact hgen 2
  · exact basis_0233_mem S f hgen

theorem basis_0237_mem : f basis_0237 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0237 generator_03 basis_0233 (by decide) step_0237
  · exact hgen 3
  · exact basis_0233_mem S f hgen

theorem basis_0238_mem : f basis_0238 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0238 generator_04 basis_0233 (by decide) step_0238
  · exact hgen 4
  · exact basis_0233_mem S f hgen

theorem basis_0239_mem : f basis_0239 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0239 generator_00 basis_0234 (by decide) step_0239
  · exact hgen 0
  · exact basis_0234_mem S f hgen

theorem basis_0240_mem : f basis_0240 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0240 generator_00 basis_0237 (by decide) step_0240
  · exact hgen 0
  · exact basis_0237_mem S f hgen

theorem basis_0241_mem : f basis_0241 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0241 generator_03 basis_0237 (by decide) step_0241
  · exact hgen 3
  · exact basis_0237_mem S f hgen

theorem basis_0242_mem : f basis_0242 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0242 generator_01 basis_0240 (by decide) step_0242
  · exact hgen 1
  · exact basis_0240_mem S f hgen

theorem basis_0243_mem : f basis_0243 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0243 generator_10 basis_0240 (by decide) step_0243
  · exact hgen 10
  · exact basis_0240_mem S f hgen

theorem basis_0244_mem : f basis_0244 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0244 generator_11 basis_0000 (by decide) step_0244
  · exact hgen 11
  · exact basis_0000_mem S f

theorem basis_0245_mem : f basis_0245 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0245 generator_11 basis_0001 (by decide) step_0245
  · exact hgen 11
  · exact basis_0001_mem S f hgen

theorem basis_0246_mem : f basis_0246 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0246 generator_11 basis_0004 (by decide) step_0246
  · exact hgen 11
  · exact basis_0004_mem S f hgen

theorem basis_0247_mem : f basis_0247 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0247 generator_11 basis_0040 (by decide) step_0247
  · exact hgen 11
  · exact basis_0040_mem S f hgen

theorem basis_0248_mem : f basis_0248 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0248 generator_00 basis_0244 (by decide) step_0248
  · exact hgen 0
  · exact basis_0244_mem S f hgen

theorem basis_0249_mem : f basis_0249 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0249 generator_01 basis_0248 (by decide) step_0249
  · exact hgen 1
  · exact basis_0248_mem S f hgen

theorem basis_0250_mem : f basis_0250 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0250 generator_12 basis_0000 (by decide) step_0250
  · exact hgen 12
  · exact basis_0000_mem S f

theorem basis_0251_mem : f basis_0251 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0251 generator_12 basis_0001 (by decide) step_0251
  · exact hgen 12
  · exact basis_0001_mem S f hgen

theorem basis_0252_mem : f basis_0252 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0252 generator_12 basis_0002 (by decide) step_0252
  · exact hgen 12
  · exact basis_0002_mem S f hgen

theorem basis_0253_mem : f basis_0253 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0253 generator_12 basis_0003 (by decide) step_0253
  · exact hgen 12
  · exact basis_0003_mem S f hgen

theorem basis_0254_mem : f basis_0254 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0254 generator_12 basis_0014 (by decide) step_0254
  · exact hgen 12
  · exact basis_0014_mem S f hgen

theorem basis_0255_mem : f basis_0255 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0255 generator_12 basis_0015 (by decide) step_0255
  · exact hgen 12
  · exact basis_0015_mem S f hgen


end

end RecognitionPhysics.Derivation.Foundation.NativeRetainedPauliCertificate
