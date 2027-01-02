import RecognitionPhysics.Derivation.Foundation.Pauli.BasisMembershipPart4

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

theorem basis_0320_mem : f basis_0320 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0320 generator_04 basis_0282 (by decide) step_0320
  · exact hgen 4
  · exact basis_0282_mem S f hgen

theorem basis_0321_mem : f basis_0321 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0321 generator_07 basis_0282 (by decide) step_0321
  · exact hgen 7
  · exact basis_0282_mem S f hgen

theorem basis_0322_mem : f basis_0322 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0322 generator_08 basis_0282 (by decide) step_0322
  · exact hgen 8
  · exact basis_0282_mem S f hgen

theorem basis_0323_mem : f basis_0323 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0323 generator_09 basis_0282 (by decide) step_0323
  · exact hgen 9
  · exact basis_0282_mem S f hgen

theorem basis_0324_mem : f basis_0324 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0324 generator_10 basis_0282 (by decide) step_0324
  · exact hgen 10
  · exact basis_0282_mem S f hgen

theorem basis_0325_mem : f basis_0325 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0325 generator_11 basis_0282 (by decide) step_0325
  · exact hgen 11
  · exact basis_0282_mem S f hgen

theorem basis_0326_mem : f basis_0326 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0326 generator_03 basis_0283 (by decide) step_0326
  · exact hgen 3
  · exact basis_0283_mem S f hgen

theorem basis_0327_mem : f basis_0327 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0327 generator_04 basis_0283 (by decide) step_0327
  · exact hgen 4
  · exact basis_0283_mem S f hgen

theorem basis_0328_mem : f basis_0328 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0328 generator_07 basis_0283 (by decide) step_0328
  · exact hgen 7
  · exact basis_0283_mem S f hgen

theorem basis_0329_mem : f basis_0329 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0329 generator_08 basis_0283 (by decide) step_0329
  · exact hgen 8
  · exact basis_0283_mem S f hgen

theorem basis_0330_mem : f basis_0330 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0330 generator_09 basis_0283 (by decide) step_0330
  · exact hgen 9
  · exact basis_0283_mem S f hgen

theorem basis_0331_mem : f basis_0331 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0331 generator_10 basis_0283 (by decide) step_0331
  · exact hgen 10
  · exact basis_0283_mem S f hgen

theorem basis_0332_mem : f basis_0332 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0332 generator_03 basis_0284 (by decide) step_0332
  · exact hgen 3
  · exact basis_0284_mem S f hgen

theorem basis_0333_mem : f basis_0333 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0333 generator_04 basis_0284 (by decide) step_0333
  · exact hgen 4
  · exact basis_0284_mem S f hgen

theorem basis_0334_mem : f basis_0334 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0334 generator_07 basis_0284 (by decide) step_0334
  · exact hgen 7
  · exact basis_0284_mem S f hgen

theorem basis_0335_mem : f basis_0335 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0335 generator_08 basis_0284 (by decide) step_0335
  · exact hgen 8
  · exact basis_0284_mem S f hgen

theorem basis_0336_mem : f basis_0336 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0336 generator_09 basis_0284 (by decide) step_0336
  · exact hgen 9
  · exact basis_0284_mem S f hgen

theorem basis_0337_mem : f basis_0337 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0337 generator_10 basis_0284 (by decide) step_0337
  · exact hgen 10
  · exact basis_0284_mem S f hgen

theorem basis_0338_mem : f basis_0338 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0338 generator_03 basis_0285 (by decide) step_0338
  · exact hgen 3
  · exact basis_0285_mem S f hgen

theorem basis_0339_mem : f basis_0339 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0339 generator_03 basis_0286 (by decide) step_0339
  · exact hgen 3
  · exact basis_0286_mem S f hgen

theorem basis_0340_mem : f basis_0340 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0340 generator_04 basis_0287 (by decide) step_0340
  · exact hgen 4
  · exact basis_0287_mem S f hgen

theorem basis_0341_mem : f basis_0341 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0341 generator_07 basis_0287 (by decide) step_0341
  · exact hgen 7
  · exact basis_0287_mem S f hgen

theorem basis_0342_mem : f basis_0342 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0342 generator_08 basis_0287 (by decide) step_0342
  · exact hgen 8
  · exact basis_0287_mem S f hgen

theorem basis_0343_mem : f basis_0343 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0343 generator_09 basis_0287 (by decide) step_0343
  · exact hgen 9
  · exact basis_0287_mem S f hgen

theorem basis_0344_mem : f basis_0344 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0344 generator_10 basis_0287 (by decide) step_0344
  · exact hgen 10
  · exact basis_0287_mem S f hgen

theorem basis_0345_mem : f basis_0345 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0345 generator_11 basis_0287 (by decide) step_0345
  · exact hgen 11
  · exact basis_0287_mem S f hgen

theorem basis_0346_mem : f basis_0346 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0346 generator_04 basis_0288 (by decide) step_0346
  · exact hgen 4
  · exact basis_0288_mem S f hgen

theorem basis_0347_mem : f basis_0347 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0347 generator_07 basis_0288 (by decide) step_0347
  · exact hgen 7
  · exact basis_0288_mem S f hgen

theorem basis_0348_mem : f basis_0348 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0348 generator_08 basis_0288 (by decide) step_0348
  · exact hgen 8
  · exact basis_0288_mem S f hgen

theorem basis_0349_mem : f basis_0349 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0349 generator_09 basis_0288 (by decide) step_0349
  · exact hgen 9
  · exact basis_0288_mem S f hgen

theorem basis_0350_mem : f basis_0350 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0350 generator_10 basis_0288 (by decide) step_0350
  · exact hgen 10
  · exact basis_0288_mem S f hgen

theorem basis_0351_mem : f basis_0351 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0351 generator_04 basis_0289 (by decide) step_0351
  · exact hgen 4
  · exact basis_0289_mem S f hgen

theorem basis_0352_mem : f basis_0352 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0352 generator_07 basis_0289 (by decide) step_0352
  · exact hgen 7
  · exact basis_0289_mem S f hgen

theorem basis_0353_mem : f basis_0353 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0353 generator_08 basis_0289 (by decide) step_0353
  · exact hgen 8
  · exact basis_0289_mem S f hgen

theorem basis_0354_mem : f basis_0354 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0354 generator_09 basis_0289 (by decide) step_0354
  · exact hgen 9
  · exact basis_0289_mem S f hgen

theorem basis_0355_mem : f basis_0355 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0355 generator_10 basis_0289 (by decide) step_0355
  · exact hgen 10
  · exact basis_0289_mem S f hgen

theorem basis_0356_mem : f basis_0356 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0356 generator_04 basis_0293 (by decide) step_0356
  · exact hgen 4
  · exact basis_0293_mem S f hgen

theorem basis_0357_mem : f basis_0357 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0357 generator_07 basis_0293 (by decide) step_0357
  · exact hgen 7
  · exact basis_0293_mem S f hgen

theorem basis_0358_mem : f basis_0358 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0358 generator_08 basis_0293 (by decide) step_0358
  · exact hgen 8
  · exact basis_0293_mem S f hgen

theorem basis_0359_mem : f basis_0359 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0359 generator_03 basis_0295 (by decide) step_0359
  · exact hgen 3
  · exact basis_0295_mem S f hgen

theorem basis_0360_mem : f basis_0360 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0360 generator_07 basis_0295 (by decide) step_0360
  · exact hgen 7
  · exact basis_0295_mem S f hgen

theorem basis_0361_mem : f basis_0361 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0361 generator_08 basis_0295 (by decide) step_0361
  · exact hgen 8
  · exact basis_0295_mem S f hgen

theorem basis_0362_mem : f basis_0362 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0362 generator_09 basis_0295 (by decide) step_0362
  · exact hgen 9
  · exact basis_0295_mem S f hgen

theorem basis_0363_mem : f basis_0363 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0363 generator_10 basis_0295 (by decide) step_0363
  · exact hgen 10
  · exact basis_0295_mem S f hgen

theorem basis_0364_mem : f basis_0364 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0364 generator_03 basis_0296 (by decide) step_0364
  · exact hgen 3
  · exact basis_0296_mem S f hgen

theorem basis_0365_mem : f basis_0365 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0365 generator_07 basis_0296 (by decide) step_0365
  · exact hgen 7
  · exact basis_0296_mem S f hgen

theorem basis_0366_mem : f basis_0366 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0366 generator_08 basis_0296 (by decide) step_0366
  · exact hgen 8
  · exact basis_0296_mem S f hgen

theorem basis_0367_mem : f basis_0367 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0367 generator_09 basis_0296 (by decide) step_0367
  · exact hgen 9
  · exact basis_0296_mem S f hgen

theorem basis_0368_mem : f basis_0368 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0368 generator_10 basis_0296 (by decide) step_0368
  · exact hgen 10
  · exact basis_0296_mem S f hgen

theorem basis_0369_mem : f basis_0369 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0369 generator_03 basis_0297 (by decide) step_0369
  · exact hgen 3
  · exact basis_0297_mem S f hgen

theorem basis_0370_mem : f basis_0370 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0370 generator_07 basis_0297 (by decide) step_0370
  · exact hgen 7
  · exact basis_0297_mem S f hgen

theorem basis_0371_mem : f basis_0371 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0371 generator_08 basis_0297 (by decide) step_0371
  · exact hgen 8
  · exact basis_0297_mem S f hgen

theorem basis_0372_mem : f basis_0372 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0372 generator_09 basis_0297 (by decide) step_0372
  · exact hgen 9
  · exact basis_0297_mem S f hgen

theorem basis_0373_mem : f basis_0373 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0373 generator_10 basis_0297 (by decide) step_0373
  · exact hgen 10
  · exact basis_0297_mem S f hgen

theorem basis_0374_mem : f basis_0374 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0374 generator_03 basis_0298 (by decide) step_0374
  · exact hgen 3
  · exact basis_0298_mem S f hgen

theorem basis_0375_mem : f basis_0375 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0375 generator_09 basis_0298 (by decide) step_0375
  · exact hgen 9
  · exact basis_0298_mem S f hgen

theorem basis_0376_mem : f basis_0376 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0376 generator_03 basis_0300 (by decide) step_0376
  · exact hgen 3
  · exact basis_0300_mem S f hgen

theorem basis_0377_mem : f basis_0377 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0377 generator_04 basis_0300 (by decide) step_0377
  · exact hgen 4
  · exact basis_0300_mem S f hgen

theorem basis_0378_mem : f basis_0378 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0378 generator_08 basis_0300 (by decide) step_0378
  · exact hgen 8
  · exact basis_0300_mem S f hgen

theorem basis_0379_mem : f basis_0379 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0379 generator_10 basis_0300 (by decide) step_0379
  · exact hgen 10
  · exact basis_0300_mem S f hgen

theorem basis_0380_mem : f basis_0380 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0380 generator_11 basis_0300 (by decide) step_0380
  · exact hgen 11
  · exact basis_0300_mem S f hgen

theorem basis_0381_mem : f basis_0381 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0381 generator_03 basis_0301 (by decide) step_0381
  · exact hgen 3
  · exact basis_0301_mem S f hgen

theorem basis_0382_mem : f basis_0382 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0382 generator_04 basis_0301 (by decide) step_0382
  · exact hgen 4
  · exact basis_0301_mem S f hgen

theorem basis_0383_mem : f basis_0383 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0383 generator_10 basis_0301 (by decide) step_0383
  · exact hgen 10
  · exact basis_0301_mem S f hgen


end

end RecognitionPhysics.Derivation.Foundation.NativeRetainedPauliCertificate
