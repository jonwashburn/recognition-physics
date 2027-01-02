import RecognitionPhysics.Derivation.Foundation.Pauli.BasisMembershipPart9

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

theorem basis_0640_mem : f basis_0640 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0640 generator_10 basis_0550 (by decide) step_0640
  · exact hgen 10
  · exact basis_0550_mem S f hgen

theorem basis_0641_mem : f basis_0641 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0641 generator_11 basis_0550 (by decide) step_0641
  · exact hgen 11
  · exact basis_0550_mem S f hgen

theorem basis_0642_mem : f basis_0642 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0642 generator_01 basis_0551 (by decide) step_0642
  · exact hgen 1
  · exact basis_0551_mem S f hgen

theorem basis_0643_mem : f basis_0643 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0643 generator_02 basis_0552 (by decide) step_0643
  · exact hgen 2
  · exact basis_0552_mem S f hgen

theorem basis_0644_mem : f basis_0644 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0644 generator_05 basis_0552 (by decide) step_0644
  · exact hgen 5
  · exact basis_0552_mem S f hgen

theorem basis_0645_mem : f basis_0645 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0645 generator_06 basis_0552 (by decide) step_0645
  · exact hgen 6
  · exact basis_0552_mem S f hgen

theorem basis_0646_mem : f basis_0646 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0646 generator_08 basis_0552 (by decide) step_0646
  · exact hgen 8
  · exact basis_0552_mem S f hgen

theorem basis_0647_mem : f basis_0647 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0647 generator_10 basis_0552 (by decide) step_0647
  · exact hgen 10
  · exact basis_0552_mem S f hgen

theorem basis_0648_mem : f basis_0648 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0648 generator_11 basis_0552 (by decide) step_0648
  · exact hgen 11
  · exact basis_0552_mem S f hgen

theorem basis_0649_mem : f basis_0649 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0649 generator_01 basis_0553 (by decide) step_0649
  · exact hgen 1
  · exact basis_0553_mem S f hgen

theorem basis_0650_mem : f basis_0650 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0650 generator_05 basis_0553 (by decide) step_0650
  · exact hgen 5
  · exact basis_0553_mem S f hgen

theorem basis_0651_mem : f basis_0651 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0651 generator_06 basis_0553 (by decide) step_0651
  · exact hgen 6
  · exact basis_0553_mem S f hgen

theorem basis_0652_mem : f basis_0652 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0652 generator_08 basis_0553 (by decide) step_0652
  · exact hgen 8
  · exact basis_0553_mem S f hgen

theorem basis_0653_mem : f basis_0653 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0653 generator_10 basis_0553 (by decide) step_0653
  · exact hgen 10
  · exact basis_0553_mem S f hgen

theorem basis_0654_mem : f basis_0654 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0654 generator_11 basis_0553 (by decide) step_0654
  · exact hgen 11
  · exact basis_0553_mem S f hgen

theorem basis_0655_mem : f basis_0655 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0655 generator_01 basis_0554 (by decide) step_0655
  · exact hgen 1
  · exact basis_0554_mem S f hgen

theorem basis_0656_mem : f basis_0656 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0656 generator_12 basis_0554 (by decide) step_0656
  · exact hgen 12
  · exact basis_0554_mem S f hgen

theorem basis_0657_mem : f basis_0657 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0657 generator_01 basis_0556 (by decide) step_0657
  · exact hgen 1
  · exact basis_0556_mem S f hgen

theorem basis_0658_mem : f basis_0658 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0658 generator_02 basis_0556 (by decide) step_0658
  · exact hgen 2
  · exact basis_0556_mem S f hgen

theorem basis_0659_mem : f basis_0659 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0659 generator_06 basis_0556 (by decide) step_0659
  · exact hgen 6
  · exact basis_0556_mem S f hgen

theorem basis_0660_mem : f basis_0660 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0660 generator_08 basis_0556 (by decide) step_0660
  · exact hgen 8
  · exact basis_0556_mem S f hgen

theorem basis_0661_mem : f basis_0661 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0661 generator_09 basis_0556 (by decide) step_0661
  · exact hgen 9
  · exact basis_0556_mem S f hgen

theorem basis_0662_mem : f basis_0662 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0662 generator_10 basis_0556 (by decide) step_0662
  · exact hgen 10
  · exact basis_0556_mem S f hgen

theorem basis_0663_mem : f basis_0663 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0663 generator_01 basis_0557 (by decide) step_0663
  · exact hgen 1
  · exact basis_0557_mem S f hgen

theorem basis_0664_mem : f basis_0664 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0664 generator_02 basis_0557 (by decide) step_0664
  · exact hgen 2
  · exact basis_0557_mem S f hgen

theorem basis_0665_mem : f basis_0665 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0665 generator_08 basis_0557 (by decide) step_0665
  · exact hgen 8
  · exact basis_0557_mem S f hgen

theorem basis_0666_mem : f basis_0666 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0666 generator_01 basis_0558 (by decide) step_0666
  · exact hgen 1
  · exact basis_0558_mem S f hgen

theorem basis_0667_mem : f basis_0667 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0667 generator_02 basis_0558 (by decide) step_0667
  · exact hgen 2
  · exact basis_0558_mem S f hgen

theorem basis_0668_mem : f basis_0668 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0668 generator_08 basis_0558 (by decide) step_0668
  · exact hgen 8
  · exact basis_0558_mem S f hgen

theorem basis_0669_mem : f basis_0669 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0669 generator_01 basis_0559 (by decide) step_0669
  · exact hgen 1
  · exact basis_0559_mem S f hgen

theorem basis_0670_mem : f basis_0670 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0670 generator_01 basis_0560 (by decide) step_0670
  · exact hgen 1
  · exact basis_0560_mem S f hgen

theorem basis_0671_mem : f basis_0671 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0671 generator_02 basis_0560 (by decide) step_0671
  · exact hgen 2
  · exact basis_0560_mem S f hgen

theorem basis_0672_mem : f basis_0672 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0672 generator_05 basis_0560 (by decide) step_0672
  · exact hgen 5
  · exact basis_0560_mem S f hgen

theorem basis_0673_mem : f basis_0673 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0673 generator_08 basis_0560 (by decide) step_0673
  · exact hgen 8
  · exact basis_0560_mem S f hgen

theorem basis_0674_mem : f basis_0674 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0674 generator_11 basis_0560 (by decide) step_0674
  · exact hgen 11
  · exact basis_0560_mem S f hgen

theorem basis_0675_mem : f basis_0675 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0675 generator_01 basis_0561 (by decide) step_0675
  · exact hgen 1
  · exact basis_0561_mem S f hgen

theorem basis_0676_mem : f basis_0676 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0676 generator_12 basis_0561 (by decide) step_0676
  · exact hgen 12
  · exact basis_0561_mem S f hgen

theorem basis_0677_mem : f basis_0677 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0677 generator_01 basis_0563 (by decide) step_0677
  · exact hgen 1
  · exact basis_0563_mem S f hgen

theorem basis_0678_mem : f basis_0678 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0678 generator_02 basis_0563 (by decide) step_0678
  · exact hgen 2
  · exact basis_0563_mem S f hgen

theorem basis_0679_mem : f basis_0679 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0679 generator_05 basis_0563 (by decide) step_0679
  · exact hgen 5
  · exact basis_0563_mem S f hgen

theorem basis_0680_mem : f basis_0680 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0680 generator_06 basis_0563 (by decide) step_0680
  · exact hgen 6
  · exact basis_0563_mem S f hgen

theorem basis_0681_mem : f basis_0681 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0681 generator_08 basis_0563 (by decide) step_0681
  · exact hgen 8
  · exact basis_0563_mem S f hgen

theorem basis_0682_mem : f basis_0682 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0682 generator_09 basis_0563 (by decide) step_0682
  · exact hgen 9
  · exact basis_0563_mem S f hgen

theorem basis_0683_mem : f basis_0683 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0683 generator_10 basis_0563 (by decide) step_0683
  · exact hgen 10
  · exact basis_0563_mem S f hgen

theorem basis_0684_mem : f basis_0684 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0684 generator_11 basis_0563 (by decide) step_0684
  · exact hgen 11
  · exact basis_0563_mem S f hgen

theorem basis_0685_mem : f basis_0685 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0685 generator_12 basis_0563 (by decide) step_0685
  · exact hgen 12
  · exact basis_0563_mem S f hgen

theorem basis_0686_mem : f basis_0686 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0686 generator_01 basis_0564 (by decide) step_0686
  · exact hgen 1
  · exact basis_0564_mem S f hgen

theorem basis_0687_mem : f basis_0687 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0687 generator_02 basis_0564 (by decide) step_0687
  · exact hgen 2
  · exact basis_0564_mem S f hgen

theorem basis_0688_mem : f basis_0688 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0688 generator_05 basis_0564 (by decide) step_0688
  · exact hgen 5
  · exact basis_0564_mem S f hgen

theorem basis_0689_mem : f basis_0689 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0689 generator_08 basis_0564 (by decide) step_0689
  · exact hgen 8
  · exact basis_0564_mem S f hgen

theorem basis_0690_mem : f basis_0690 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0690 generator_10 basis_0564 (by decide) step_0690
  · exact hgen 10
  · exact basis_0564_mem S f hgen

theorem basis_0691_mem : f basis_0691 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0691 generator_11 basis_0564 (by decide) step_0691
  · exact hgen 11
  · exact basis_0564_mem S f hgen

theorem basis_0692_mem : f basis_0692 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0692 generator_01 basis_0565 (by decide) step_0692
  · exact hgen 1
  · exact basis_0565_mem S f hgen

theorem basis_0693_mem : f basis_0693 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0693 generator_12 basis_0565 (by decide) step_0693
  · exact hgen 12
  · exact basis_0565_mem S f hgen

theorem basis_0694_mem : f basis_0694 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0694 generator_02 basis_0566 (by decide) step_0694
  · exact hgen 2
  · exact basis_0566_mem S f hgen

theorem basis_0695_mem : f basis_0695 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0695 generator_05 basis_0566 (by decide) step_0695
  · exact hgen 5
  · exact basis_0566_mem S f hgen

theorem basis_0696_mem : f basis_0696 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0696 generator_06 basis_0566 (by decide) step_0696
  · exact hgen 6
  · exact basis_0566_mem S f hgen

theorem basis_0697_mem : f basis_0697 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0697 generator_08 basis_0566 (by decide) step_0697
  · exact hgen 8
  · exact basis_0566_mem S f hgen

theorem basis_0698_mem : f basis_0698 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0698 generator_10 basis_0566 (by decide) step_0698
  · exact hgen 10
  · exact basis_0566_mem S f hgen

theorem basis_0699_mem : f basis_0699 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0699 generator_11 basis_0566 (by decide) step_0699
  · exact hgen 11
  · exact basis_0566_mem S f hgen

theorem basis_0700_mem : f basis_0700 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0700 generator_01 basis_0567 (by decide) step_0700
  · exact hgen 1
  · exact basis_0567_mem S f hgen

theorem basis_0701_mem : f basis_0701 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0701 generator_05 basis_0567 (by decide) step_0701
  · exact hgen 5
  · exact basis_0567_mem S f hgen

theorem basis_0702_mem : f basis_0702 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0702 generator_06 basis_0567 (by decide) step_0702
  · exact hgen 6
  · exact basis_0567_mem S f hgen

theorem basis_0703_mem : f basis_0703 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0703 generator_08 basis_0567 (by decide) step_0703
  · exact hgen 8
  · exact basis_0567_mem S f hgen


end

end RecognitionPhysics.Derivation.Foundation.NativeRetainedPauliCertificate
