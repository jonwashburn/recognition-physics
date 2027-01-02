import RecognitionPhysics.Derivation.Foundation.Pauli.BasisMembershipPart6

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

theorem basis_0448_mem : f basis_0448 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0448 generator_01 basis_0417 (by decide) step_0448
  · exact hgen 1
  · exact basis_0417_mem S f hgen

theorem basis_0449_mem : f basis_0449 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0449 generator_01 basis_0418 (by decide) step_0449
  · exact hgen 1
  · exact basis_0418_mem S f hgen

theorem basis_0450_mem : f basis_0450 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0450 generator_10 basis_0418 (by decide) step_0450
  · exact hgen 10
  · exact basis_0418_mem S f hgen

theorem basis_0451_mem : f basis_0451 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0451 generator_01 basis_0419 (by decide) step_0451
  · exact hgen 1
  · exact basis_0419_mem S f hgen

theorem basis_0452_mem : f basis_0452 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0452 generator_01 basis_0420 (by decide) step_0452
  · exact hgen 1
  · exact basis_0420_mem S f hgen

theorem basis_0453_mem : f basis_0453 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0453 generator_01 basis_0421 (by decide) step_0453
  · exact hgen 1
  · exact basis_0421_mem S f hgen

theorem basis_0454_mem : f basis_0454 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0454 generator_01 basis_0422 (by decide) step_0454
  · exact hgen 1
  · exact basis_0422_mem S f hgen

theorem basis_0455_mem : f basis_0455 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0455 generator_01 basis_0423 (by decide) step_0455
  · exact hgen 1
  · exact basis_0423_mem S f hgen

theorem basis_0456_mem : f basis_0456 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0456 generator_01 basis_0424 (by decide) step_0456
  · exact hgen 1
  · exact basis_0424_mem S f hgen

theorem basis_0457_mem : f basis_0457 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0457 generator_01 basis_0425 (by decide) step_0457
  · exact hgen 1
  · exact basis_0425_mem S f hgen

theorem basis_0458_mem : f basis_0458 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0458 generator_01 basis_0426 (by decide) step_0458
  · exact hgen 1
  · exact basis_0426_mem S f hgen

theorem basis_0459_mem : f basis_0459 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0459 generator_01 basis_0427 (by decide) step_0459
  · exact hgen 1
  · exact basis_0427_mem S f hgen

theorem basis_0460_mem : f basis_0460 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0460 generator_01 basis_0428 (by decide) step_0460
  · exact hgen 1
  · exact basis_0428_mem S f hgen

theorem basis_0461_mem : f basis_0461 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0461 generator_01 basis_0429 (by decide) step_0461
  · exact hgen 1
  · exact basis_0429_mem S f hgen

theorem basis_0462_mem : f basis_0462 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0462 generator_01 basis_0430 (by decide) step_0462
  · exact hgen 1
  · exact basis_0430_mem S f hgen

theorem basis_0463_mem : f basis_0463 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0463 generator_01 basis_0431 (by decide) step_0463
  · exact hgen 1
  · exact basis_0431_mem S f hgen

theorem basis_0464_mem : f basis_0464 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0464 generator_01 basis_0432 (by decide) step_0464
  · exact hgen 1
  · exact basis_0432_mem S f hgen

theorem basis_0465_mem : f basis_0465 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0465 generator_01 basis_0433 (by decide) step_0465
  · exact hgen 1
  · exact basis_0433_mem S f hgen

theorem basis_0466_mem : f basis_0466 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0466 generator_10 basis_0433 (by decide) step_0466
  · exact hgen 10
  · exact basis_0433_mem S f hgen

theorem basis_0467_mem : f basis_0467 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0467 generator_01 basis_0434 (by decide) step_0467
  · exact hgen 1
  · exact basis_0434_mem S f hgen

theorem basis_0468_mem : f basis_0468 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0468 generator_01 basis_0435 (by decide) step_0468
  · exact hgen 1
  · exact basis_0435_mem S f hgen

theorem basis_0469_mem : f basis_0469 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0469 generator_10 basis_0435 (by decide) step_0469
  · exact hgen 10
  · exact basis_0435_mem S f hgen

theorem basis_0470_mem : f basis_0470 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0470 generator_01 basis_0436 (by decide) step_0470
  · exact hgen 1
  · exact basis_0436_mem S f hgen

theorem basis_0471_mem : f basis_0471 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0471 generator_10 basis_0436 (by decide) step_0471
  · exact hgen 10
  · exact basis_0436_mem S f hgen

theorem basis_0472_mem : f basis_0472 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0472 generator_01 basis_0437 (by decide) step_0472
  · exact hgen 1
  · exact basis_0437_mem S f hgen

theorem basis_0473_mem : f basis_0473 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0473 generator_10 basis_0437 (by decide) step_0473
  · exact hgen 10
  · exact basis_0437_mem S f hgen

theorem basis_0474_mem : f basis_0474 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0474 generator_01 basis_0438 (by decide) step_0474
  · exact hgen 1
  · exact basis_0438_mem S f hgen

theorem basis_0475_mem : f basis_0475 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0475 generator_01 basis_0439 (by decide) step_0475
  · exact hgen 1
  · exact basis_0439_mem S f hgen

theorem basis_0476_mem : f basis_0476 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0476 generator_10 basis_0439 (by decide) step_0476
  · exact hgen 10
  · exact basis_0439_mem S f hgen

theorem basis_0477_mem : f basis_0477 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0477 generator_01 basis_0440 (by decide) step_0477
  · exact hgen 1
  · exact basis_0440_mem S f hgen

theorem basis_0478_mem : f basis_0478 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0478 generator_01 basis_0441 (by decide) step_0478
  · exact hgen 1
  · exact basis_0441_mem S f hgen

theorem basis_0479_mem : f basis_0479 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0479 generator_01 basis_0442 (by decide) step_0479
  · exact hgen 1
  · exact basis_0442_mem S f hgen

theorem basis_0480_mem : f basis_0480 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0480 generator_01 basis_0443 (by decide) step_0480
  · exact hgen 1
  · exact basis_0443_mem S f hgen

theorem basis_0481_mem : f basis_0481 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0481 generator_01 basis_0444 (by decide) step_0481
  · exact hgen 1
  · exact basis_0444_mem S f hgen

theorem basis_0482_mem : f basis_0482 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0482 generator_13 basis_0000 (by decide) step_0482
  · exact hgen 13
  · exact basis_0000_mem S f

theorem basis_0483_mem : f basis_0483 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0483 generator_13 basis_0001 (by decide) step_0483
  · exact hgen 13
  · exact basis_0001_mem S f hgen

theorem basis_0484_mem : f basis_0484 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0484 generator_13 basis_0004 (by decide) step_0484
  · exact hgen 13
  · exact basis_0004_mem S f hgen

theorem basis_0485_mem : f basis_0485 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0485 generator_13 basis_0006 (by decide) step_0485
  · exact hgen 13
  · exact basis_0006_mem S f hgen

theorem basis_0486_mem : f basis_0486 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0486 generator_13 basis_0008 (by decide) step_0486
  · exact hgen 13
  · exact basis_0008_mem S f hgen

theorem basis_0487_mem : f basis_0487 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0487 generator_13 basis_0010 (by decide) step_0487
  · exact hgen 13
  · exact basis_0010_mem S f hgen

theorem basis_0488_mem : f basis_0488 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0488 generator_13 basis_0012 (by decide) step_0488
  · exact hgen 13
  · exact basis_0012_mem S f hgen

theorem basis_0489_mem : f basis_0489 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0489 generator_13 basis_0013 (by decide) step_0489
  · exact hgen 13
  · exact basis_0013_mem S f hgen

theorem basis_0490_mem : f basis_0490 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0490 generator_13 basis_0018 (by decide) step_0490
  · exact hgen 13
  · exact basis_0018_mem S f hgen

theorem basis_0491_mem : f basis_0491 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0491 generator_13 basis_0020 (by decide) step_0491
  · exact hgen 13
  · exact basis_0020_mem S f hgen

theorem basis_0492_mem : f basis_0492 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0492 generator_13 basis_0022 (by decide) step_0492
  · exact hgen 13
  · exact basis_0022_mem S f hgen

theorem basis_0493_mem : f basis_0493 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0493 generator_13 basis_0023 (by decide) step_0493
  · exact hgen 13
  · exact basis_0023_mem S f hgen

theorem basis_0494_mem : f basis_0494 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0494 generator_13 basis_0024 (by decide) step_0494
  · exact hgen 13
  · exact basis_0024_mem S f hgen

theorem basis_0495_mem : f basis_0495 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0495 generator_13 basis_0025 (by decide) step_0495
  · exact hgen 13
  · exact basis_0025_mem S f hgen

theorem basis_0496_mem : f basis_0496 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0496 generator_13 basis_0026 (by decide) step_0496
  · exact hgen 13
  · exact basis_0026_mem S f hgen

theorem basis_0497_mem : f basis_0497 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0497 generator_13 basis_0027 (by decide) step_0497
  · exact hgen 13
  · exact basis_0027_mem S f hgen

theorem basis_0498_mem : f basis_0498 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0498 generator_13 basis_0065 (by decide) step_0498
  · exact hgen 13
  · exact basis_0065_mem S f hgen

theorem basis_0499_mem : f basis_0499 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0499 generator_13 basis_0068 (by decide) step_0499
  · exact hgen 13
  · exact basis_0068_mem S f hgen

theorem basis_0500_mem : f basis_0500 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0500 generator_13 basis_0080 (by decide) step_0500
  · exact hgen 13
  · exact basis_0080_mem S f hgen

theorem basis_0501_mem : f basis_0501 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0501 generator_13 basis_0094 (by decide) step_0501
  · exact hgen 13
  · exact basis_0094_mem S f hgen

theorem basis_0502_mem : f basis_0502 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0502 generator_13 basis_0104 (by decide) step_0502
  · exact hgen 13
  · exact basis_0104_mem S f hgen

theorem basis_0503_mem : f basis_0503 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0503 generator_13 basis_0106 (by decide) step_0503
  · exact hgen 13
  · exact basis_0106_mem S f hgen

theorem basis_0504_mem : f basis_0504 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0504 generator_13 basis_0107 (by decide) step_0504
  · exact hgen 13
  · exact basis_0107_mem S f hgen

theorem basis_0505_mem : f basis_0505 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0505 generator_13 basis_0108 (by decide) step_0505
  · exact hgen 13
  · exact basis_0108_mem S f hgen

theorem basis_0506_mem : f basis_0506 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0506 generator_13 basis_0119 (by decide) step_0506
  · exact hgen 13
  · exact basis_0119_mem S f hgen

theorem basis_0507_mem : f basis_0507 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0507 generator_13 basis_0121 (by decide) step_0507
  · exact hgen 13
  · exact basis_0121_mem S f hgen

theorem basis_0508_mem : f basis_0508 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0508 generator_13 basis_0137 (by decide) step_0508
  · exact hgen 13
  · exact basis_0137_mem S f hgen

theorem basis_0509_mem : f basis_0509 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0509 generator_13 basis_0167 (by decide) step_0509
  · exact hgen 13
  · exact basis_0167_mem S f hgen

theorem basis_0510_mem : f basis_0510 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0510 generator_13 basis_0171 (by decide) step_0510
  · exact hgen 13
  · exact basis_0171_mem S f hgen

theorem basis_0511_mem : f basis_0511 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0511 generator_13 basis_0172 (by decide) step_0511
  · exact hgen 13
  · exact basis_0172_mem S f hgen


end

end RecognitionPhysics.Derivation.Foundation.NativeRetainedPauliCertificate
