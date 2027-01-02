import RecognitionPhysics.Derivation.Foundation.Pauli.BasisMembershipPart7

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

theorem basis_0512_mem : f basis_0512 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0512 generator_13 basis_0175 (by decide) step_0512
  · exact hgen 13
  · exact basis_0175_mem S f hgen

theorem basis_0513_mem : f basis_0513 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0513 generator_13 basis_0179 (by decide) step_0513
  · exact hgen 13
  · exact basis_0179_mem S f hgen

theorem basis_0514_mem : f basis_0514 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0514 generator_13 basis_0183 (by decide) step_0514
  · exact hgen 13
  · exact basis_0183_mem S f hgen

theorem basis_0515_mem : f basis_0515 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0515 generator_13 basis_0187 (by decide) step_0515
  · exact hgen 13
  · exact basis_0187_mem S f hgen

theorem basis_0516_mem : f basis_0516 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0516 generator_13 basis_0189 (by decide) step_0516
  · exact hgen 13
  · exact basis_0189_mem S f hgen

theorem basis_0517_mem : f basis_0517 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0517 generator_13 basis_0190 (by decide) step_0517
  · exact hgen 13
  · exact basis_0190_mem S f hgen

theorem basis_0518_mem : f basis_0518 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0518 generator_13 basis_0281 (by decide) step_0518
  · exact hgen 13
  · exact basis_0281_mem S f hgen

theorem basis_0519_mem : f basis_0519 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0519 generator_13 basis_0282 (by decide) step_0519
  · exact hgen 13
  · exact basis_0282_mem S f hgen

theorem basis_0520_mem : f basis_0520 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0520 generator_13 basis_0283 (by decide) step_0520
  · exact hgen 13
  · exact basis_0283_mem S f hgen

theorem basis_0521_mem : f basis_0521 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0521 generator_13 basis_0284 (by decide) step_0521
  · exact hgen 13
  · exact basis_0284_mem S f hgen

theorem basis_0522_mem : f basis_0522 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0522 generator_13 basis_0285 (by decide) step_0522
  · exact hgen 13
  · exact basis_0285_mem S f hgen

theorem basis_0523_mem : f basis_0523 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0523 generator_13 basis_0286 (by decide) step_0523
  · exact hgen 13
  · exact basis_0286_mem S f hgen

theorem basis_0524_mem : f basis_0524 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0524 generator_13 basis_0287 (by decide) step_0524
  · exact hgen 13
  · exact basis_0287_mem S f hgen

theorem basis_0525_mem : f basis_0525 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0525 generator_13 basis_0288 (by decide) step_0525
  · exact hgen 13
  · exact basis_0288_mem S f hgen

theorem basis_0526_mem : f basis_0526 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0526 generator_13 basis_0289 (by decide) step_0526
  · exact hgen 13
  · exact basis_0289_mem S f hgen

theorem basis_0527_mem : f basis_0527 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0527 generator_13 basis_0293 (by decide) step_0527
  · exact hgen 13
  · exact basis_0293_mem S f hgen

theorem basis_0528_mem : f basis_0528 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0528 generator_13 basis_0294 (by decide) step_0528
  · exact hgen 13
  · exact basis_0294_mem S f hgen

theorem basis_0529_mem : f basis_0529 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0529 generator_13 basis_0295 (by decide) step_0529
  · exact hgen 13
  · exact basis_0295_mem S f hgen

theorem basis_0530_mem : f basis_0530 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0530 generator_13 basis_0296 (by decide) step_0530
  · exact hgen 13
  · exact basis_0296_mem S f hgen

theorem basis_0531_mem : f basis_0531 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0531 generator_13 basis_0297 (by decide) step_0531
  · exact hgen 13
  · exact basis_0297_mem S f hgen

theorem basis_0532_mem : f basis_0532 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0532 generator_13 basis_0300 (by decide) step_0532
  · exact hgen 13
  · exact basis_0300_mem S f hgen

theorem basis_0533_mem : f basis_0533 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0533 generator_13 basis_0307 (by decide) step_0533
  · exact hgen 13
  · exact basis_0307_mem S f hgen

theorem basis_0534_mem : f basis_0534 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0534 generator_13 basis_0308 (by decide) step_0534
  · exact hgen 13
  · exact basis_0308_mem S f hgen

theorem basis_0535_mem : f basis_0535 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0535 generator_13 basis_0309 (by decide) step_0535
  · exact hgen 13
  · exact basis_0309_mem S f hgen

theorem basis_0536_mem : f basis_0536 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0536 generator_13 basis_0310 (by decide) step_0536
  · exact hgen 13
  · exact basis_0310_mem S f hgen

theorem basis_0537_mem : f basis_0537 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0537 generator_13 basis_0311 (by decide) step_0537
  · exact hgen 13
  · exact basis_0311_mem S f hgen

theorem basis_0538_mem : f basis_0538 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0538 generator_00 basis_0482 (by decide) step_0538
  · exact hgen 0
  · exact basis_0482_mem S f hgen

theorem basis_0539_mem : f basis_0539 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0539 generator_00 basis_0483 (by decide) step_0539
  · exact hgen 0
  · exact basis_0483_mem S f hgen

theorem basis_0540_mem : f basis_0540 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0540 generator_00 basis_0484 (by decide) step_0540
  · exact hgen 0
  · exact basis_0484_mem S f hgen

theorem basis_0541_mem : f basis_0541 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0541 generator_00 basis_0485 (by decide) step_0541
  · exact hgen 0
  · exact basis_0485_mem S f hgen

theorem basis_0542_mem : f basis_0542 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0542 generator_00 basis_0486 (by decide) step_0542
  · exact hgen 0
  · exact basis_0486_mem S f hgen

theorem basis_0543_mem : f basis_0543 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0543 generator_00 basis_0487 (by decide) step_0543
  · exact hgen 0
  · exact basis_0487_mem S f hgen

theorem basis_0544_mem : f basis_0544 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0544 generator_00 basis_0490 (by decide) step_0544
  · exact hgen 0
  · exact basis_0490_mem S f hgen

theorem basis_0545_mem : f basis_0545 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0545 generator_00 basis_0491 (by decide) step_0545
  · exact hgen 0
  · exact basis_0491_mem S f hgen

theorem basis_0546_mem : f basis_0546 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0546 generator_00 basis_0492 (by decide) step_0546
  · exact hgen 0
  · exact basis_0492_mem S f hgen

theorem basis_0547_mem : f basis_0547 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0547 generator_00 basis_0493 (by decide) step_0547
  · exact hgen 0
  · exact basis_0493_mem S f hgen

theorem basis_0548_mem : f basis_0548 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0548 generator_00 basis_0494 (by decide) step_0548
  · exact hgen 0
  · exact basis_0494_mem S f hgen

theorem basis_0549_mem : f basis_0549 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0549 generator_00 basis_0495 (by decide) step_0549
  · exact hgen 0
  · exact basis_0495_mem S f hgen

theorem basis_0550_mem : f basis_0550 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0550 generator_00 basis_0496 (by decide) step_0550
  · exact hgen 0
  · exact basis_0496_mem S f hgen

theorem basis_0551_mem : f basis_0551 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0551 generator_00 basis_0497 (by decide) step_0551
  · exact hgen 0
  · exact basis_0497_mem S f hgen

theorem basis_0552_mem : f basis_0552 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0552 generator_00 basis_0498 (by decide) step_0552
  · exact hgen 0
  · exact basis_0498_mem S f hgen

theorem basis_0553_mem : f basis_0553 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0553 generator_00 basis_0499 (by decide) step_0553
  · exact hgen 0
  · exact basis_0499_mem S f hgen

theorem basis_0554_mem : f basis_0554 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0554 generator_00 basis_0500 (by decide) step_0554
  · exact hgen 0
  · exact basis_0500_mem S f hgen

theorem basis_0555_mem : f basis_0555 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0555 generator_00 basis_0501 (by decide) step_0555
  · exact hgen 0
  · exact basis_0501_mem S f hgen

theorem basis_0556_mem : f basis_0556 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0556 generator_00 basis_0502 (by decide) step_0556
  · exact hgen 0
  · exact basis_0502_mem S f hgen

theorem basis_0557_mem : f basis_0557 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0557 generator_00 basis_0503 (by decide) step_0557
  · exact hgen 0
  · exact basis_0503_mem S f hgen

theorem basis_0558_mem : f basis_0558 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0558 generator_00 basis_0504 (by decide) step_0558
  · exact hgen 0
  · exact basis_0504_mem S f hgen

theorem basis_0559_mem : f basis_0559 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0559 generator_00 basis_0505 (by decide) step_0559
  · exact hgen 0
  · exact basis_0505_mem S f hgen

theorem basis_0560_mem : f basis_0560 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0560 generator_00 basis_0506 (by decide) step_0560
  · exact hgen 0
  · exact basis_0506_mem S f hgen

theorem basis_0561_mem : f basis_0561 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0561 generator_00 basis_0507 (by decide) step_0561
  · exact hgen 0
  · exact basis_0507_mem S f hgen

theorem basis_0562_mem : f basis_0562 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0562 generator_00 basis_0508 (by decide) step_0562
  · exact hgen 0
  · exact basis_0508_mem S f hgen

theorem basis_0563_mem : f basis_0563 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0563 generator_00 basis_0509 (by decide) step_0563
  · exact hgen 0
  · exact basis_0509_mem S f hgen

theorem basis_0564_mem : f basis_0564 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0564 generator_00 basis_0510 (by decide) step_0564
  · exact hgen 0
  · exact basis_0510_mem S f hgen

theorem basis_0565_mem : f basis_0565 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0565 generator_00 basis_0511 (by decide) step_0565
  · exact hgen 0
  · exact basis_0511_mem S f hgen

theorem basis_0566_mem : f basis_0566 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0566 generator_00 basis_0513 (by decide) step_0566
  · exact hgen 0
  · exact basis_0513_mem S f hgen

theorem basis_0567_mem : f basis_0567 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0567 generator_00 basis_0514 (by decide) step_0567
  · exact hgen 0
  · exact basis_0514_mem S f hgen

theorem basis_0568_mem : f basis_0568 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0568 generator_00 basis_0515 (by decide) step_0568
  · exact hgen 0
  · exact basis_0515_mem S f hgen

theorem basis_0569_mem : f basis_0569 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0569 generator_00 basis_0516 (by decide) step_0569
  · exact hgen 0
  · exact basis_0516_mem S f hgen

theorem basis_0570_mem : f basis_0570 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0570 generator_00 basis_0517 (by decide) step_0570
  · exact hgen 0
  · exact basis_0517_mem S f hgen

theorem basis_0571_mem : f basis_0571 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0571 generator_00 basis_0518 (by decide) step_0571
  · exact hgen 0
  · exact basis_0518_mem S f hgen

theorem basis_0572_mem : f basis_0572 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0572 generator_00 basis_0519 (by decide) step_0572
  · exact hgen 0
  · exact basis_0519_mem S f hgen

theorem basis_0573_mem : f basis_0573 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0573 generator_00 basis_0522 (by decide) step_0573
  · exact hgen 0
  · exact basis_0522_mem S f hgen

theorem basis_0574_mem : f basis_0574 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0574 generator_00 basis_0523 (by decide) step_0574
  · exact hgen 0
  · exact basis_0523_mem S f hgen

theorem basis_0575_mem : f basis_0575 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0575 generator_00 basis_0524 (by decide) step_0575
  · exact hgen 0
  · exact basis_0524_mem S f hgen


end

end RecognitionPhysics.Derivation.Foundation.NativeRetainedPauliCertificate
