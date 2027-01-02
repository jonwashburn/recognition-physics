import RecognitionPhysics.Derivation.Foundation.Pauli.BasisMembershipPart10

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

theorem basis_0704_mem : f basis_0704 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0704 generator_10 basis_0567 (by decide) step_0704
  · exact hgen 10
  · exact basis_0567_mem S f hgen

theorem basis_0705_mem : f basis_0705 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0705 generator_11 basis_0567 (by decide) step_0705
  · exact hgen 11
  · exact basis_0567_mem S f hgen

theorem basis_0706_mem : f basis_0706 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0706 generator_01 basis_0568 (by decide) step_0706
  · exact hgen 1
  · exact basis_0568_mem S f hgen

theorem basis_0707_mem : f basis_0707 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0707 generator_02 basis_0568 (by decide) step_0707
  · exact hgen 2
  · exact basis_0568_mem S f hgen

theorem basis_0708_mem : f basis_0708 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0708 generator_08 basis_0568 (by decide) step_0708
  · exact hgen 8
  · exact basis_0568_mem S f hgen

theorem basis_0709_mem : f basis_0709 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0709 generator_01 basis_0571 (by decide) step_0709
  · exact hgen 1
  · exact basis_0571_mem S f hgen

theorem basis_0710_mem : f basis_0710 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0710 generator_02 basis_0571 (by decide) step_0710
  · exact hgen 2
  · exact basis_0571_mem S f hgen

theorem basis_0711_mem : f basis_0711 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0711 generator_08 basis_0571 (by decide) step_0711
  · exact hgen 8
  · exact basis_0571_mem S f hgen

theorem basis_0712_mem : f basis_0712 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0712 generator_09 basis_0571 (by decide) step_0712
  · exact hgen 9
  · exact basis_0571_mem S f hgen

theorem basis_0713_mem : f basis_0713 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0713 generator_01 basis_0572 (by decide) step_0713
  · exact hgen 1
  · exact basis_0572_mem S f hgen

theorem basis_0714_mem : f basis_0714 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0714 generator_02 basis_0572 (by decide) step_0714
  · exact hgen 2
  · exact basis_0572_mem S f hgen

theorem basis_0715_mem : f basis_0715 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0715 generator_08 basis_0572 (by decide) step_0715
  · exact hgen 8
  · exact basis_0572_mem S f hgen

theorem basis_0716_mem : f basis_0716 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0716 generator_09 basis_0572 (by decide) step_0716
  · exact hgen 9
  · exact basis_0572_mem S f hgen

theorem basis_0717_mem : f basis_0717 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0717 generator_01 basis_0575 (by decide) step_0717
  · exact hgen 1
  · exact basis_0575_mem S f hgen

theorem basis_0718_mem : f basis_0718 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0718 generator_02 basis_0575 (by decide) step_0718
  · exact hgen 2
  · exact basis_0575_mem S f hgen

theorem basis_0719_mem : f basis_0719 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0719 generator_08 basis_0575 (by decide) step_0719
  · exact hgen 8
  · exact basis_0575_mem S f hgen

theorem basis_0720_mem : f basis_0720 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0720 generator_09 basis_0575 (by decide) step_0720
  · exact hgen 9
  · exact basis_0575_mem S f hgen

theorem basis_0721_mem : f basis_0721 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0721 generator_01 basis_0577 (by decide) step_0721
  · exact hgen 1
  · exact basis_0577_mem S f hgen

theorem basis_0722_mem : f basis_0722 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0722 generator_08 basis_0577 (by decide) step_0722
  · exact hgen 8
  · exact basis_0577_mem S f hgen

theorem basis_0723_mem : f basis_0723 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0723 generator_01 basis_0578 (by decide) step_0723
  · exact hgen 1
  · exact basis_0578_mem S f hgen

theorem basis_0724_mem : f basis_0724 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0724 generator_08 basis_0578 (by decide) step_0724
  · exact hgen 8
  · exact basis_0578_mem S f hgen

theorem basis_0725_mem : f basis_0725 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0725 generator_00 basis_0579 (by decide) step_0725
  · exact hgen 0
  · exact basis_0579_mem S f hgen

theorem basis_0726_mem : f basis_0726 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0726 generator_00 basis_0580 (by decide) step_0726
  · exact hgen 0
  · exact basis_0580_mem S f hgen

theorem basis_0727_mem : f basis_0727 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0727 generator_00 basis_0581 (by decide) step_0727
  · exact hgen 0
  · exact basis_0581_mem S f hgen

theorem basis_0728_mem : f basis_0728 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0728 generator_00 basis_0587 (by decide) step_0728
  · exact hgen 0
  · exact basis_0587_mem S f hgen

theorem basis_0729_mem : f basis_0729 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0729 generator_00 basis_0588 (by decide) step_0729
  · exact hgen 0
  · exact basis_0588_mem S f hgen

theorem basis_0730_mem : f basis_0730 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0730 generator_00 basis_0589 (by decide) step_0730
  · exact hgen 0
  · exact basis_0589_mem S f hgen

theorem basis_0731_mem : f basis_0731 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0731 generator_00 basis_0590 (by decide) step_0731
  · exact hgen 0
  · exact basis_0590_mem S f hgen

theorem basis_0732_mem : f basis_0732 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0732 generator_00 basis_0596 (by decide) step_0732
  · exact hgen 0
  · exact basis_0596_mem S f hgen

theorem basis_0733_mem : f basis_0733 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0733 generator_00 basis_0597 (by decide) step_0733
  · exact hgen 0
  · exact basis_0597_mem S f hgen

theorem basis_0734_mem : f basis_0734 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0734 generator_00 basis_0598 (by decide) step_0734
  · exact hgen 0
  · exact basis_0598_mem S f hgen

theorem basis_0735_mem : f basis_0735 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0735 generator_00 basis_0604 (by decide) step_0735
  · exact hgen 0
  · exact basis_0604_mem S f hgen

theorem basis_0736_mem : f basis_0736 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0736 generator_00 basis_0605 (by decide) step_0736
  · exact hgen 0
  · exact basis_0605_mem S f hgen

theorem basis_0737_mem : f basis_0737 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0737 generator_00 basis_0606 (by decide) step_0737
  · exact hgen 0
  · exact basis_0606_mem S f hgen

theorem basis_0738_mem : f basis_0738 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0738 generator_00 basis_0618 (by decide) step_0738
  · exact hgen 0
  · exact basis_0618_mem S f hgen

theorem basis_0739_mem : f basis_0739 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0739 generator_00 basis_0619 (by decide) step_0739
  · exact hgen 0
  · exact basis_0619_mem S f hgen

theorem basis_0740_mem : f basis_0740 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0740 generator_00 basis_0624 (by decide) step_0740
  · exact hgen 0
  · exact basis_0624_mem S f hgen

theorem basis_0741_mem : f basis_0741 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0741 generator_00 basis_0625 (by decide) step_0741
  · exact hgen 0
  · exact basis_0625_mem S f hgen

theorem basis_0742_mem : f basis_0742 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0742 generator_00 basis_0626 (by decide) step_0742
  · exact hgen 0
  · exact basis_0626_mem S f hgen

theorem basis_0743_mem : f basis_0743 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0743 generator_00 basis_0631 (by decide) step_0743
  · exact hgen 0
  · exact basis_0631_mem S f hgen

theorem basis_0744_mem : f basis_0744 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0744 generator_00 basis_0643 (by decide) step_0744
  · exact hgen 0
  · exact basis_0643_mem S f hgen

theorem basis_0745_mem : f basis_0745 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0745 generator_00 basis_0644 (by decide) step_0745
  · exact hgen 0
  · exact basis_0644_mem S f hgen

theorem basis_0746_mem : f basis_0746 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0746 generator_00 basis_0649 (by decide) step_0746
  · exact hgen 0
  · exact basis_0649_mem S f hgen

theorem basis_0747_mem : f basis_0747 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0747 generator_00 basis_0650 (by decide) step_0747
  · exact hgen 0
  · exact basis_0650_mem S f hgen

theorem basis_0748_mem : f basis_0748 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0748 generator_00 basis_0656 (by decide) step_0748
  · exact hgen 0
  · exact basis_0656_mem S f hgen

theorem basis_0749_mem : f basis_0749 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0749 generator_00 basis_0657 (by decide) step_0749
  · exact hgen 0
  · exact basis_0657_mem S f hgen

theorem basis_0750_mem : f basis_0750 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0750 generator_00 basis_0658 (by decide) step_0750
  · exact hgen 0
  · exact basis_0658_mem S f hgen

theorem basis_0751_mem : f basis_0751 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0751 generator_00 basis_0663 (by decide) step_0751
  · exact hgen 0
  · exact basis_0663_mem S f hgen

theorem basis_0752_mem : f basis_0752 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0752 generator_00 basis_0666 (by decide) step_0752
  · exact hgen 0
  · exact basis_0666_mem S f hgen

theorem basis_0753_mem : f basis_0753 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0753 generator_00 basis_0670 (by decide) step_0753
  · exact hgen 0
  · exact basis_0670_mem S f hgen

theorem basis_0754_mem : f basis_0754 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0754 generator_00 basis_0671 (by decide) step_0754
  · exact hgen 0
  · exact basis_0671_mem S f hgen

theorem basis_0755_mem : f basis_0755 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0755 generator_00 basis_0676 (by decide) step_0755
  · exact hgen 0
  · exact basis_0676_mem S f hgen

theorem basis_0756_mem : f basis_0756 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0756 generator_00 basis_0677 (by decide) step_0756
  · exact hgen 0
  · exact basis_0677_mem S f hgen

theorem basis_0757_mem : f basis_0757 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0757 generator_00 basis_0678 (by decide) step_0757
  · exact hgen 0
  · exact basis_0678_mem S f hgen

theorem basis_0758_mem : f basis_0758 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0758 generator_00 basis_0679 (by decide) step_0758
  · exact hgen 0
  · exact basis_0679_mem S f hgen

theorem basis_0759_mem : f basis_0759 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0759 generator_00 basis_0685 (by decide) step_0759
  · exact hgen 0
  · exact basis_0685_mem S f hgen

theorem basis_0760_mem : f basis_0760 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0760 generator_00 basis_0693 (by decide) step_0760
  · exact hgen 0
  · exact basis_0693_mem S f hgen

theorem basis_0761_mem : f basis_0761 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0761 generator_00 basis_0694 (by decide) step_0761
  · exact hgen 0
  · exact basis_0694_mem S f hgen

theorem basis_0762_mem : f basis_0762 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0762 generator_00 basis_0695 (by decide) step_0762
  · exact hgen 0
  · exact basis_0695_mem S f hgen

theorem basis_0763_mem : f basis_0763 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0763 generator_00 basis_0700 (by decide) step_0763
  · exact hgen 0
  · exact basis_0700_mem S f hgen

theorem basis_0764_mem : f basis_0764 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0764 generator_00 basis_0701 (by decide) step_0764
  · exact hgen 0
  · exact basis_0701_mem S f hgen

theorem basis_0765_mem : f basis_0765 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0765 generator_00 basis_0706 (by decide) step_0765
  · exact hgen 0
  · exact basis_0706_mem S f hgen

theorem basis_0766_mem : f basis_0766 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0766 generator_03 basis_0725 (by decide) step_0766
  · exact hgen 3
  · exact basis_0725_mem S f hgen

theorem basis_0767_mem : f basis_0767 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0767 generator_08 basis_0725 (by decide) step_0767
  · exact hgen 8
  · exact basis_0725_mem S f hgen


end

end RecognitionPhysics.Derivation.Foundation.NativeRetainedPauliCertificate
