import RecognitionPhysics.Derivation.Foundation.Pauli.BasisMembershipPart5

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

theorem basis_0384_mem : f basis_0384 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0384 generator_03 basis_0302 (by decide) step_0384
  · exact hgen 3
  · exact basis_0302_mem S f hgen

theorem basis_0385_mem : f basis_0385 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0385 generator_04 basis_0302 (by decide) step_0385
  · exact hgen 4
  · exact basis_0302_mem S f hgen

theorem basis_0386_mem : f basis_0386 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0386 generator_10 basis_0302 (by decide) step_0386
  · exact hgen 10
  · exact basis_0302_mem S f hgen

theorem basis_0387_mem : f basis_0387 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0387 generator_03 basis_0303 (by decide) step_0387
  · exact hgen 3
  · exact basis_0303_mem S f hgen

theorem basis_0388_mem : f basis_0388 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0388 generator_03 basis_0304 (by decide) step_0388
  · exact hgen 3
  · exact basis_0304_mem S f hgen

theorem basis_0389_mem : f basis_0389 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0389 generator_04 basis_0304 (by decide) step_0389
  · exact hgen 4
  · exact basis_0304_mem S f hgen

theorem basis_0390_mem : f basis_0390 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0390 generator_07 basis_0304 (by decide) step_0390
  · exact hgen 7
  · exact basis_0304_mem S f hgen

theorem basis_0391_mem : f basis_0391 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0391 generator_09 basis_0304 (by decide) step_0391
  · exact hgen 9
  · exact basis_0304_mem S f hgen

theorem basis_0392_mem : f basis_0392 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0392 generator_10 basis_0304 (by decide) step_0392
  · exact hgen 10
  · exact basis_0304_mem S f hgen

theorem basis_0393_mem : f basis_0393 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0393 generator_11 basis_0304 (by decide) step_0393
  · exact hgen 11
  · exact basis_0304_mem S f hgen

theorem basis_0394_mem : f basis_0394 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0394 generator_03 basis_0305 (by decide) step_0394
  · exact hgen 3
  · exact basis_0305_mem S f hgen

theorem basis_0395_mem : f basis_0395 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0395 generator_04 basis_0305 (by decide) step_0395
  · exact hgen 4
  · exact basis_0305_mem S f hgen

theorem basis_0396_mem : f basis_0396 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0396 generator_09 basis_0305 (by decide) step_0396
  · exact hgen 9
  · exact basis_0305_mem S f hgen

theorem basis_0397_mem : f basis_0397 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0397 generator_03 basis_0307 (by decide) step_0397
  · exact hgen 3
  · exact basis_0307_mem S f hgen

theorem basis_0398_mem : f basis_0398 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0398 generator_04 basis_0307 (by decide) step_0398
  · exact hgen 4
  · exact basis_0307_mem S f hgen

theorem basis_0399_mem : f basis_0399 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0399 generator_08 basis_0307 (by decide) step_0399
  · exact hgen 8
  · exact basis_0307_mem S f hgen

theorem basis_0400_mem : f basis_0400 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0400 generator_10 basis_0307 (by decide) step_0400
  · exact hgen 10
  · exact basis_0307_mem S f hgen

theorem basis_0401_mem : f basis_0401 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0401 generator_04 basis_0308 (by decide) step_0401
  · exact hgen 4
  · exact basis_0308_mem S f hgen

theorem basis_0402_mem : f basis_0402 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0402 generator_08 basis_0308 (by decide) step_0402
  · exact hgen 8
  · exact basis_0308_mem S f hgen

theorem basis_0403_mem : f basis_0403 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0403 generator_03 basis_0309 (by decide) step_0403
  · exact hgen 3
  · exact basis_0309_mem S f hgen

theorem basis_0404_mem : f basis_0404 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0404 generator_04 basis_0309 (by decide) step_0404
  · exact hgen 4
  · exact basis_0309_mem S f hgen

theorem basis_0405_mem : f basis_0405 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0405 generator_07 basis_0309 (by decide) step_0405
  · exact hgen 7
  · exact basis_0309_mem S f hgen

theorem basis_0406_mem : f basis_0406 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0406 generator_08 basis_0309 (by decide) step_0406
  · exact hgen 8
  · exact basis_0309_mem S f hgen

theorem basis_0407_mem : f basis_0407 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0407 generator_09 basis_0309 (by decide) step_0407
  · exact hgen 9
  · exact basis_0309_mem S f hgen

theorem basis_0408_mem : f basis_0408 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0408 generator_10 basis_0309 (by decide) step_0408
  · exact hgen 10
  · exact basis_0309_mem S f hgen

theorem basis_0409_mem : f basis_0409 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0409 generator_11 basis_0309 (by decide) step_0409
  · exact hgen 11
  · exact basis_0309_mem S f hgen

theorem basis_0410_mem : f basis_0410 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0410 generator_07 basis_0310 (by decide) step_0410
  · exact hgen 7
  · exact basis_0310_mem S f hgen

theorem basis_0411_mem : f basis_0411 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0411 generator_07 basis_0311 (by decide) step_0411
  · exact hgen 7
  · exact basis_0311_mem S f hgen

theorem basis_0412_mem : f basis_0412 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0412 generator_08 basis_0311 (by decide) step_0412
  · exact hgen 8
  · exact basis_0311_mem S f hgen

theorem basis_0413_mem : f basis_0413 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0413 generator_09 basis_0311 (by decide) step_0413
  · exact hgen 9
  · exact basis_0311_mem S f hgen

theorem basis_0414_mem : f basis_0414 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0414 generator_10 basis_0311 (by decide) step_0414
  · exact hgen 10
  · exact basis_0311_mem S f hgen

theorem basis_0415_mem : f basis_0415 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0415 generator_00 basis_0312 (by decide) step_0415
  · exact hgen 0
  · exact basis_0312_mem S f hgen

theorem basis_0416_mem : f basis_0416 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0416 generator_00 basis_0313 (by decide) step_0416
  · exact hgen 0
  · exact basis_0313_mem S f hgen

theorem basis_0417_mem : f basis_0417 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0417 generator_00 basis_0314 (by decide) step_0417
  · exact hgen 0
  · exact basis_0314_mem S f hgen

theorem basis_0418_mem : f basis_0418 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0418 generator_00 basis_0319 (by decide) step_0418
  · exact hgen 0
  · exact basis_0319_mem S f hgen

theorem basis_0419_mem : f basis_0419 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0419 generator_00 basis_0320 (by decide) step_0419
  · exact hgen 0
  · exact basis_0320_mem S f hgen

theorem basis_0420_mem : f basis_0420 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0420 generator_00 basis_0321 (by decide) step_0420
  · exact hgen 0
  · exact basis_0321_mem S f hgen

theorem basis_0421_mem : f basis_0421 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0421 generator_00 basis_0340 (by decide) step_0421
  · exact hgen 0
  · exact basis_0340_mem S f hgen

theorem basis_0422_mem : f basis_0422 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0422 generator_00 basis_0341 (by decide) step_0422
  · exact hgen 0
  · exact basis_0341_mem S f hgen

theorem basis_0423_mem : f basis_0423 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0423 generator_00 basis_0346 (by decide) step_0423
  · exact hgen 0
  · exact basis_0346_mem S f hgen

theorem basis_0424_mem : f basis_0424 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0424 generator_00 basis_0347 (by decide) step_0424
  · exact hgen 0
  · exact basis_0347_mem S f hgen

theorem basis_0425_mem : f basis_0425 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0425 generator_00 basis_0351 (by decide) step_0425
  · exact hgen 0
  · exact basis_0351_mem S f hgen

theorem basis_0426_mem : f basis_0426 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0426 generator_00 basis_0352 (by decide) step_0426
  · exact hgen 0
  · exact basis_0352_mem S f hgen

theorem basis_0427_mem : f basis_0427 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0427 generator_00 basis_0359 (by decide) step_0427
  · exact hgen 0
  · exact basis_0359_mem S f hgen

theorem basis_0428_mem : f basis_0428 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0428 generator_00 basis_0360 (by decide) step_0428
  · exact hgen 0
  · exact basis_0360_mem S f hgen

theorem basis_0429_mem : f basis_0429 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0429 generator_00 basis_0364 (by decide) step_0429
  · exact hgen 0
  · exact basis_0364_mem S f hgen

theorem basis_0430_mem : f basis_0430 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0430 generator_00 basis_0365 (by decide) step_0430
  · exact hgen 0
  · exact basis_0365_mem S f hgen

theorem basis_0431_mem : f basis_0431 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0431 generator_00 basis_0369 (by decide) step_0431
  · exact hgen 0
  · exact basis_0369_mem S f hgen

theorem basis_0432_mem : f basis_0432 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0432 generator_00 basis_0370 (by decide) step_0432
  · exact hgen 0
  · exact basis_0370_mem S f hgen

theorem basis_0433_mem : f basis_0433 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0433 generator_00 basis_0376 (by decide) step_0433
  · exact hgen 0
  · exact basis_0376_mem S f hgen

theorem basis_0434_mem : f basis_0434 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0434 generator_00 basis_0377 (by decide) step_0434
  · exact hgen 0
  · exact basis_0377_mem S f hgen

theorem basis_0435_mem : f basis_0435 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0435 generator_00 basis_0381 (by decide) step_0435
  · exact hgen 0
  · exact basis_0381_mem S f hgen

theorem basis_0436_mem : f basis_0436 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0436 generator_00 basis_0384 (by decide) step_0436
  · exact hgen 0
  · exact basis_0384_mem S f hgen

theorem basis_0437_mem : f basis_0437 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0437 generator_00 basis_0388 (by decide) step_0437
  · exact hgen 0
  · exact basis_0388_mem S f hgen

theorem basis_0438_mem : f basis_0438 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0438 generator_00 basis_0389 (by decide) step_0438
  · exact hgen 0
  · exact basis_0389_mem S f hgen

theorem basis_0439_mem : f basis_0439 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0439 generator_00 basis_0397 (by decide) step_0439
  · exact hgen 0
  · exact basis_0397_mem S f hgen

theorem basis_0440_mem : f basis_0440 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0440 generator_00 basis_0398 (by decide) step_0440
  · exact hgen 0
  · exact basis_0398_mem S f hgen

theorem basis_0441_mem : f basis_0441 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0441 generator_00 basis_0403 (by decide) step_0441
  · exact hgen 0
  · exact basis_0403_mem S f hgen

theorem basis_0442_mem : f basis_0442 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0442 generator_00 basis_0404 (by decide) step_0442
  · exact hgen 0
  · exact basis_0404_mem S f hgen

theorem basis_0443_mem : f basis_0443 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0443 generator_00 basis_0405 (by decide) step_0443
  · exact hgen 0
  · exact basis_0405_mem S f hgen

theorem basis_0444_mem : f basis_0444 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0444 generator_00 basis_0411 (by decide) step_0444
  · exact hgen 0
  · exact basis_0411_mem S f hgen

theorem basis_0445_mem : f basis_0445 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0445 generator_01 basis_0415 (by decide) step_0445
  · exact hgen 1
  · exact basis_0415_mem S f hgen

theorem basis_0446_mem : f basis_0446 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0446 generator_10 basis_0415 (by decide) step_0446
  · exact hgen 10
  · exact basis_0415_mem S f hgen

theorem basis_0447_mem : f basis_0447 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0447 generator_01 basis_0416 (by decide) step_0447
  · exact hgen 1
  · exact basis_0416_mem S f hgen


end

end RecognitionPhysics.Derivation.Foundation.NativeRetainedPauliCertificate
