import RecognitionPhysics.Derivation.Foundation.Pauli.BasisMembershipPart8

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

theorem basis_0576_mem : f basis_0576 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0576 generator_00 basis_0528 (by decide) step_0576
  · exact hgen 0
  · exact basis_0528_mem S f hgen

theorem basis_0577_mem : f basis_0577 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0577 generator_00 basis_0533 (by decide) step_0577
  · exact hgen 0
  · exact basis_0533_mem S f hgen

theorem basis_0578_mem : f basis_0578 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0578 generator_00 basis_0535 (by decide) step_0578
  · exact hgen 0
  · exact basis_0535_mem S f hgen

theorem basis_0579_mem : f basis_0579 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0579 generator_01 basis_0538 (by decide) step_0579
  · exact hgen 1
  · exact basis_0538_mem S f hgen

theorem basis_0580_mem : f basis_0580 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0580 generator_02 basis_0538 (by decide) step_0580
  · exact hgen 2
  · exact basis_0538_mem S f hgen

theorem basis_0581_mem : f basis_0581 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0581 generator_05 basis_0538 (by decide) step_0581
  · exact hgen 5
  · exact basis_0538_mem S f hgen

theorem basis_0582_mem : f basis_0582 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0582 generator_06 basis_0538 (by decide) step_0582
  · exact hgen 6
  · exact basis_0538_mem S f hgen

theorem basis_0583_mem : f basis_0583 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0583 generator_08 basis_0538 (by decide) step_0583
  · exact hgen 8
  · exact basis_0538_mem S f hgen

theorem basis_0584_mem : f basis_0584 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0584 generator_09 basis_0538 (by decide) step_0584
  · exact hgen 9
  · exact basis_0538_mem S f hgen

theorem basis_0585_mem : f basis_0585 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0585 generator_10 basis_0538 (by decide) step_0585
  · exact hgen 10
  · exact basis_0538_mem S f hgen

theorem basis_0586_mem : f basis_0586 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0586 generator_11 basis_0538 (by decide) step_0586
  · exact hgen 11
  · exact basis_0538_mem S f hgen

theorem basis_0587_mem : f basis_0587 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0587 generator_12 basis_0538 (by decide) step_0587
  · exact hgen 12
  · exact basis_0538_mem S f hgen

theorem basis_0588_mem : f basis_0588 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0588 generator_01 basis_0539 (by decide) step_0588
  · exact hgen 1
  · exact basis_0539_mem S f hgen

theorem basis_0589_mem : f basis_0589 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0589 generator_02 basis_0539 (by decide) step_0589
  · exact hgen 2
  · exact basis_0539_mem S f hgen

theorem basis_0590_mem : f basis_0590 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0590 generator_05 basis_0539 (by decide) step_0590
  · exact hgen 5
  · exact basis_0539_mem S f hgen

theorem basis_0591_mem : f basis_0591 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0591 generator_06 basis_0539 (by decide) step_0591
  · exact hgen 6
  · exact basis_0539_mem S f hgen

theorem basis_0592_mem : f basis_0592 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0592 generator_08 basis_0539 (by decide) step_0592
  · exact hgen 8
  · exact basis_0539_mem S f hgen

theorem basis_0593_mem : f basis_0593 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0593 generator_09 basis_0539 (by decide) step_0593
  · exact hgen 9
  · exact basis_0539_mem S f hgen

theorem basis_0594_mem : f basis_0594 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0594 generator_10 basis_0539 (by decide) step_0594
  · exact hgen 10
  · exact basis_0539_mem S f hgen

theorem basis_0595_mem : f basis_0595 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0595 generator_11 basis_0539 (by decide) step_0595
  · exact hgen 11
  · exact basis_0539_mem S f hgen

theorem basis_0596_mem : f basis_0596 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0596 generator_12 basis_0539 (by decide) step_0596
  · exact hgen 12
  · exact basis_0539_mem S f hgen

theorem basis_0597_mem : f basis_0597 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0597 generator_02 basis_0540 (by decide) step_0597
  · exact hgen 2
  · exact basis_0540_mem S f hgen

theorem basis_0598_mem : f basis_0598 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0598 generator_05 basis_0540 (by decide) step_0598
  · exact hgen 5
  · exact basis_0540_mem S f hgen

theorem basis_0599_mem : f basis_0599 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0599 generator_06 basis_0540 (by decide) step_0599
  · exact hgen 6
  · exact basis_0540_mem S f hgen

theorem basis_0600_mem : f basis_0600 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0600 generator_08 basis_0540 (by decide) step_0600
  · exact hgen 8
  · exact basis_0540_mem S f hgen

theorem basis_0601_mem : f basis_0601 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0601 generator_09 basis_0540 (by decide) step_0601
  · exact hgen 9
  · exact basis_0540_mem S f hgen

theorem basis_0602_mem : f basis_0602 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0602 generator_10 basis_0540 (by decide) step_0602
  · exact hgen 10
  · exact basis_0540_mem S f hgen

theorem basis_0603_mem : f basis_0603 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0603 generator_11 basis_0540 (by decide) step_0603
  · exact hgen 11
  · exact basis_0540_mem S f hgen

theorem basis_0604_mem : f basis_0604 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0604 generator_12 basis_0540 (by decide) step_0604
  · exact hgen 12
  · exact basis_0540_mem S f hgen

theorem basis_0605_mem : f basis_0605 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0605 generator_02 basis_0541 (by decide) step_0605
  · exact hgen 2
  · exact basis_0541_mem S f hgen

theorem basis_0606_mem : f basis_0606 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0606 generator_05 basis_0541 (by decide) step_0606
  · exact hgen 5
  · exact basis_0541_mem S f hgen

theorem basis_0607_mem : f basis_0607 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0607 generator_06 basis_0541 (by decide) step_0607
  · exact hgen 6
  · exact basis_0541_mem S f hgen

theorem basis_0608_mem : f basis_0608 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0608 generator_08 basis_0541 (by decide) step_0608
  · exact hgen 8
  · exact basis_0541_mem S f hgen

theorem basis_0609_mem : f basis_0609 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0609 generator_09 basis_0541 (by decide) step_0609
  · exact hgen 9
  · exact basis_0541_mem S f hgen

theorem basis_0610_mem : f basis_0610 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0610 generator_10 basis_0541 (by decide) step_0610
  · exact hgen 10
  · exact basis_0541_mem S f hgen

theorem basis_0611_mem : f basis_0611 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0611 generator_11 basis_0541 (by decide) step_0611
  · exact hgen 11
  · exact basis_0541_mem S f hgen

theorem basis_0612_mem : f basis_0612 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0612 generator_02 basis_0542 (by decide) step_0612
  · exact hgen 2
  · exact basis_0542_mem S f hgen

theorem basis_0613_mem : f basis_0613 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0613 generator_05 basis_0542 (by decide) step_0613
  · exact hgen 5
  · exact basis_0542_mem S f hgen

theorem basis_0614_mem : f basis_0614 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0614 generator_08 basis_0542 (by decide) step_0614
  · exact hgen 8
  · exact basis_0542_mem S f hgen

theorem basis_0615_mem : f basis_0615 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0615 generator_02 basis_0543 (by decide) step_0615
  · exact hgen 2
  · exact basis_0543_mem S f hgen

theorem basis_0616_mem : f basis_0616 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0616 generator_05 basis_0543 (by decide) step_0616
  · exact hgen 5
  · exact basis_0543_mem S f hgen

theorem basis_0617_mem : f basis_0617 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0617 generator_08 basis_0543 (by decide) step_0617
  · exact hgen 8
  · exact basis_0543_mem S f hgen

theorem basis_0618_mem : f basis_0618 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0618 generator_01 basis_0544 (by decide) step_0618
  · exact hgen 1
  · exact basis_0544_mem S f hgen

theorem basis_0619_mem : f basis_0619 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0619 generator_05 basis_0544 (by decide) step_0619
  · exact hgen 5
  · exact basis_0544_mem S f hgen

theorem basis_0620_mem : f basis_0620 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0620 generator_06 basis_0544 (by decide) step_0620
  · exact hgen 6
  · exact basis_0544_mem S f hgen

theorem basis_0621_mem : f basis_0621 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0621 generator_08 basis_0544 (by decide) step_0621
  · exact hgen 8
  · exact basis_0544_mem S f hgen

theorem basis_0622_mem : f basis_0622 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0622 generator_10 basis_0544 (by decide) step_0622
  · exact hgen 10
  · exact basis_0544_mem S f hgen

theorem basis_0623_mem : f basis_0623 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0623 generator_11 basis_0544 (by decide) step_0623
  · exact hgen 11
  · exact basis_0544_mem S f hgen

theorem basis_0624_mem : f basis_0624 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0624 generator_12 basis_0544 (by decide) step_0624
  · exact hgen 12
  · exact basis_0544_mem S f hgen

theorem basis_0625_mem : f basis_0625 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0625 generator_01 basis_0545 (by decide) step_0625
  · exact hgen 1
  · exact basis_0545_mem S f hgen

theorem basis_0626_mem : f basis_0626 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0626 generator_05 basis_0545 (by decide) step_0626
  · exact hgen 5
  · exact basis_0545_mem S f hgen

theorem basis_0627_mem : f basis_0627 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0627 generator_06 basis_0545 (by decide) step_0627
  · exact hgen 6
  · exact basis_0545_mem S f hgen

theorem basis_0628_mem : f basis_0628 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0628 generator_08 basis_0545 (by decide) step_0628
  · exact hgen 8
  · exact basis_0545_mem S f hgen

theorem basis_0629_mem : f basis_0629 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0629 generator_10 basis_0545 (by decide) step_0629
  · exact hgen 10
  · exact basis_0545_mem S f hgen

theorem basis_0630_mem : f basis_0630 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0630 generator_11 basis_0545 (by decide) step_0630
  · exact hgen 11
  · exact basis_0545_mem S f hgen

theorem basis_0631_mem : f basis_0631 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0631 generator_12 basis_0545 (by decide) step_0631
  · exact hgen 12
  · exact basis_0545_mem S f hgen

theorem basis_0632_mem : f basis_0632 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0632 generator_01 basis_0548 (by decide) step_0632
  · exact hgen 1
  · exact basis_0548_mem S f hgen

theorem basis_0633_mem : f basis_0633 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0633 generator_08 basis_0548 (by decide) step_0633
  · exact hgen 8
  · exact basis_0548_mem S f hgen

theorem basis_0634_mem : f basis_0634 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0634 generator_01 basis_0549 (by decide) step_0634
  · exact hgen 1
  · exact basis_0549_mem S f hgen

theorem basis_0635_mem : f basis_0635 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0635 generator_08 basis_0549 (by decide) step_0635
  · exact hgen 8
  · exact basis_0549_mem S f hgen

theorem basis_0636_mem : f basis_0636 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0636 generator_01 basis_0550 (by decide) step_0636
  · exact hgen 1
  · exact basis_0550_mem S f hgen

theorem basis_0637_mem : f basis_0637 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0637 generator_02 basis_0550 (by decide) step_0637
  · exact hgen 2
  · exact basis_0550_mem S f hgen

theorem basis_0638_mem : f basis_0638 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0638 generator_05 basis_0550 (by decide) step_0638
  · exact hgen 5
  · exact basis_0550_mem S f hgen

theorem basis_0639_mem : f basis_0639 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0639 generator_08 basis_0550 (by decide) step_0639
  · exact hgen 8
  · exact basis_0550_mem S f hgen


end

end RecognitionPhysics.Derivation.Foundation.NativeRetainedPauliCertificate
