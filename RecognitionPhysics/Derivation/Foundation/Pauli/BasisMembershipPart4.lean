import RecognitionPhysics.Derivation.Foundation.Pauli.BasisMembershipPart3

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

theorem basis_0256_mem : f basis_0256 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0256 generator_12 basis_0040 (by decide) step_0256
  · exact hgen 12
  · exact basis_0040_mem S f hgen

theorem basis_0257_mem : f basis_0257 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0257 generator_12 basis_0042 (by decide) step_0257
  · exact hgen 12
  · exact basis_0042_mem S f hgen

theorem basis_0258_mem : f basis_0258 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0258 generator_12 basis_0044 (by decide) step_0258
  · exact hgen 12
  · exact basis_0044_mem S f hgen

theorem basis_0259_mem : f basis_0259 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0259 generator_12 basis_0045 (by decide) step_0259
  · exact hgen 12
  · exact basis_0045_mem S f hgen

theorem basis_0260_mem : f basis_0260 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0260 generator_12 basis_0048 (by decide) step_0260
  · exact hgen 12
  · exact basis_0048_mem S f hgen

theorem basis_0261_mem : f basis_0261 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0261 generator_12 basis_0049 (by decide) step_0261
  · exact hgen 12
  · exact basis_0049_mem S f hgen

theorem basis_0262_mem : f basis_0262 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0262 generator_12 basis_0052 (by decide) step_0262
  · exact hgen 12
  · exact basis_0052_mem S f hgen

theorem basis_0263_mem : f basis_0263 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0263 generator_12 basis_0053 (by decide) step_0263
  · exact hgen 12
  · exact basis_0053_mem S f hgen

theorem basis_0264_mem : f basis_0264 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0264 generator_12 basis_0086 (by decide) step_0264
  · exact hgen 12
  · exact basis_0086_mem S f hgen

theorem basis_0265_mem : f basis_0265 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0265 generator_12 basis_0088 (by decide) step_0265
  · exact hgen 12
  · exact basis_0088_mem S f hgen

theorem basis_0266_mem : f basis_0266 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0266 generator_12 basis_0089 (by decide) step_0266
  · exact hgen 12
  · exact basis_0089_mem S f hgen

theorem basis_0267_mem : f basis_0267 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0267 generator_12 basis_0090 (by decide) step_0267
  · exact hgen 12
  · exact basis_0090_mem S f hgen

theorem basis_0268_mem : f basis_0268 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0268 generator_12 basis_0113 (by decide) step_0268
  · exact hgen 12
  · exact basis_0113_mem S f hgen

theorem basis_0269_mem : f basis_0269 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0269 generator_12 basis_0128 (by decide) step_0269
  · exact hgen 12
  · exact basis_0128_mem S f hgen

theorem basis_0270_mem : f basis_0270 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0270 generator_12 basis_0130 (by decide) step_0270
  · exact hgen 12
  · exact basis_0130_mem S f hgen

theorem basis_0271_mem : f basis_0271 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0271 generator_12 basis_0131 (by decide) step_0271
  · exact hgen 12
  · exact basis_0131_mem S f hgen

theorem basis_0272_mem : f basis_0272 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0272 generator_12 basis_0132 (by decide) step_0272
  · exact hgen 12
  · exact basis_0132_mem S f hgen

theorem basis_0273_mem : f basis_0273 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0273 generator_12 basis_0167 (by decide) step_0273
  · exact hgen 12
  · exact basis_0167_mem S f hgen

theorem basis_0274_mem : f basis_0274 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0274 generator_12 basis_0169 (by decide) step_0274
  · exact hgen 12
  · exact basis_0169_mem S f hgen

theorem basis_0275_mem : f basis_0275 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0275 generator_12 basis_0170 (by decide) step_0275
  · exact hgen 12
  · exact basis_0170_mem S f hgen

theorem basis_0276_mem : f basis_0276 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0276 generator_12 basis_0212 (by decide) step_0276
  · exact hgen 12
  · exact basis_0212_mem S f hgen

theorem basis_0277_mem : f basis_0277 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0277 generator_12 basis_0214 (by decide) step_0277
  · exact hgen 12
  · exact basis_0214_mem S f hgen

theorem basis_0278_mem : f basis_0278 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0278 generator_12 basis_0233 (by decide) step_0278
  · exact hgen 12
  · exact basis_0233_mem S f hgen

theorem basis_0279_mem : f basis_0279 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0279 generator_12 basis_0235 (by decide) step_0279
  · exact hgen 12
  · exact basis_0235_mem S f hgen

theorem basis_0280_mem : f basis_0280 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0280 generator_12 basis_0240 (by decide) step_0280
  · exact hgen 12
  · exact basis_0240_mem S f hgen

theorem basis_0281_mem : f basis_0281 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0281 generator_00 basis_0250 (by decide) step_0281
  · exact hgen 0
  · exact basis_0250_mem S f hgen

theorem basis_0282_mem : f basis_0282 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0282 generator_00 basis_0251 (by decide) step_0282
  · exact hgen 0
  · exact basis_0251_mem S f hgen

theorem basis_0283_mem : f basis_0283 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0283 generator_00 basis_0252 (by decide) step_0283
  · exact hgen 0
  · exact basis_0252_mem S f hgen

theorem basis_0284_mem : f basis_0284 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0284 generator_00 basis_0253 (by decide) step_0284
  · exact hgen 0
  · exact basis_0253_mem S f hgen

theorem basis_0285_mem : f basis_0285 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0285 generator_00 basis_0254 (by decide) step_0285
  · exact hgen 0
  · exact basis_0254_mem S f hgen

theorem basis_0286_mem : f basis_0286 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0286 generator_00 basis_0255 (by decide) step_0286
  · exact hgen 0
  · exact basis_0255_mem S f hgen

theorem basis_0287_mem : f basis_0287 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0287 generator_00 basis_0256 (by decide) step_0287
  · exact hgen 0
  · exact basis_0256_mem S f hgen

theorem basis_0288_mem : f basis_0288 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0288 generator_00 basis_0257 (by decide) step_0288
  · exact hgen 0
  · exact basis_0257_mem S f hgen

theorem basis_0289_mem : f basis_0289 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0289 generator_00 basis_0258 (by decide) step_0289
  · exact hgen 0
  · exact basis_0258_mem S f hgen

theorem basis_0290_mem : f basis_0290 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0290 generator_00 basis_0259 (by decide) step_0290
  · exact hgen 0
  · exact basis_0259_mem S f hgen

theorem basis_0291_mem : f basis_0291 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0291 generator_00 basis_0260 (by decide) step_0291
  · exact hgen 0
  · exact basis_0260_mem S f hgen

theorem basis_0292_mem : f basis_0292 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0292 generator_00 basis_0261 (by decide) step_0292
  · exact hgen 0
  · exact basis_0261_mem S f hgen

theorem basis_0293_mem : f basis_0293 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0293 generator_00 basis_0262 (by decide) step_0293
  · exact hgen 0
  · exact basis_0262_mem S f hgen

theorem basis_0294_mem : f basis_0294 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0294 generator_00 basis_0263 (by decide) step_0294
  · exact hgen 0
  · exact basis_0263_mem S f hgen

theorem basis_0295_mem : f basis_0295 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0295 generator_00 basis_0264 (by decide) step_0295
  · exact hgen 0
  · exact basis_0264_mem S f hgen

theorem basis_0296_mem : f basis_0296 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0296 generator_00 basis_0265 (by decide) step_0296
  · exact hgen 0
  · exact basis_0265_mem S f hgen

theorem basis_0297_mem : f basis_0297 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0297 generator_00 basis_0266 (by decide) step_0297
  · exact hgen 0
  · exact basis_0266_mem S f hgen

theorem basis_0298_mem : f basis_0298 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0298 generator_00 basis_0267 (by decide) step_0298
  · exact hgen 0
  · exact basis_0267_mem S f hgen

theorem basis_0299_mem : f basis_0299 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0299 generator_00 basis_0268 (by decide) step_0299
  · exact hgen 0
  · exact basis_0268_mem S f hgen

theorem basis_0300_mem : f basis_0300 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0300 generator_00 basis_0269 (by decide) step_0300
  · exact hgen 0
  · exact basis_0269_mem S f hgen

theorem basis_0301_mem : f basis_0301 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0301 generator_00 basis_0270 (by decide) step_0301
  · exact hgen 0
  · exact basis_0270_mem S f hgen

theorem basis_0302_mem : f basis_0302 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0302 generator_00 basis_0271 (by decide) step_0302
  · exact hgen 0
  · exact basis_0271_mem S f hgen

theorem basis_0303_mem : f basis_0303 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0303 generator_00 basis_0272 (by decide) step_0303
  · exact hgen 0
  · exact basis_0272_mem S f hgen

theorem basis_0304_mem : f basis_0304 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0304 generator_00 basis_0273 (by decide) step_0304
  · exact hgen 0
  · exact basis_0273_mem S f hgen

theorem basis_0305_mem : f basis_0305 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0305 generator_00 basis_0274 (by decide) step_0305
  · exact hgen 0
  · exact basis_0274_mem S f hgen

theorem basis_0306_mem : f basis_0306 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0306 generator_00 basis_0275 (by decide) step_0306
  · exact hgen 0
  · exact basis_0275_mem S f hgen

theorem basis_0307_mem : f basis_0307 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0307 generator_00 basis_0276 (by decide) step_0307
  · exact hgen 0
  · exact basis_0276_mem S f hgen

theorem basis_0308_mem : f basis_0308 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0308 generator_00 basis_0277 (by decide) step_0308
  · exact hgen 0
  · exact basis_0277_mem S f hgen

theorem basis_0309_mem : f basis_0309 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0309 generator_00 basis_0278 (by decide) step_0309
  · exact hgen 0
  · exact basis_0278_mem S f hgen

theorem basis_0310_mem : f basis_0310 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0310 generator_00 basis_0279 (by decide) step_0310
  · exact hgen 0
  · exact basis_0279_mem S f hgen

theorem basis_0311_mem : f basis_0311 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0311 generator_00 basis_0280 (by decide) step_0311
  · exact hgen 0
  · exact basis_0280_mem S f hgen

theorem basis_0312_mem : f basis_0312 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0312 generator_03 basis_0281 (by decide) step_0312
  · exact hgen 3
  · exact basis_0281_mem S f hgen

theorem basis_0313_mem : f basis_0313 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0313 generator_04 basis_0281 (by decide) step_0313
  · exact hgen 4
  · exact basis_0281_mem S f hgen

theorem basis_0314_mem : f basis_0314 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0314 generator_07 basis_0281 (by decide) step_0314
  · exact hgen 7
  · exact basis_0281_mem S f hgen

theorem basis_0315_mem : f basis_0315 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0315 generator_08 basis_0281 (by decide) step_0315
  · exact hgen 8
  · exact basis_0281_mem S f hgen

theorem basis_0316_mem : f basis_0316 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0316 generator_09 basis_0281 (by decide) step_0316
  · exact hgen 9
  · exact basis_0281_mem S f hgen

theorem basis_0317_mem : f basis_0317 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0317 generator_10 basis_0281 (by decide) step_0317
  · exact hgen 10
  · exact basis_0281_mem S f hgen

theorem basis_0318_mem : f basis_0318 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0318 generator_11 basis_0281 (by decide) step_0318
  · exact hgen 11
  · exact basis_0281_mem S f hgen

theorem basis_0319_mem : f basis_0319 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0319 generator_03 basis_0282 (by decide) step_0319
  · exact hgen 3
  · exact basis_0282_mem S f hgen


end

end RecognitionPhysics.Derivation.Foundation.NativeRetainedPauliCertificate
