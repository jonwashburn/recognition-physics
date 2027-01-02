import RecognitionPhysics.Derivation.Foundation.Pauli.BasisMembershipPart11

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

theorem basis_0768_mem : f basis_0768 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0768 generator_03 basis_0726 (by decide) step_0768
  · exact hgen 3
  · exact basis_0726_mem S f hgen

theorem basis_0769_mem : f basis_0769 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0769 generator_03 basis_0727 (by decide) step_0769
  · exact hgen 3
  · exact basis_0727_mem S f hgen

theorem basis_0770_mem : f basis_0770 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0770 generator_03 basis_0728 (by decide) step_0770
  · exact hgen 3
  · exact basis_0728_mem S f hgen

theorem basis_0771_mem : f basis_0771 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0771 generator_04 basis_0728 (by decide) step_0771
  · exact hgen 4
  · exact basis_0728_mem S f hgen

theorem basis_0772_mem : f basis_0772 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0772 generator_07 basis_0728 (by decide) step_0772
  · exact hgen 7
  · exact basis_0728_mem S f hgen

theorem basis_0773_mem : f basis_0773 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0773 generator_09 basis_0728 (by decide) step_0773
  · exact hgen 9
  · exact basis_0728_mem S f hgen

theorem basis_0774_mem : f basis_0774 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0774 generator_10 basis_0728 (by decide) step_0774
  · exact hgen 10
  · exact basis_0728_mem S f hgen

theorem basis_0775_mem : f basis_0775 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0775 generator_11 basis_0728 (by decide) step_0775
  · exact hgen 11
  · exact basis_0728_mem S f hgen

theorem basis_0776_mem : f basis_0776 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0776 generator_03 basis_0729 (by decide) step_0776
  · exact hgen 3
  · exact basis_0729_mem S f hgen

theorem basis_0777_mem : f basis_0777 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0777 generator_08 basis_0729 (by decide) step_0777
  · exact hgen 8
  · exact basis_0729_mem S f hgen

theorem basis_0778_mem : f basis_0778 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0778 generator_03 basis_0730 (by decide) step_0778
  · exact hgen 3
  · exact basis_0730_mem S f hgen

theorem basis_0779_mem : f basis_0779 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0779 generator_03 basis_0731 (by decide) step_0779
  · exact hgen 3
  · exact basis_0731_mem S f hgen

theorem basis_0780_mem : f basis_0780 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0780 generator_03 basis_0732 (by decide) step_0780
  · exact hgen 3
  · exact basis_0732_mem S f hgen

theorem basis_0781_mem : f basis_0781 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0781 generator_04 basis_0732 (by decide) step_0781
  · exact hgen 4
  · exact basis_0732_mem S f hgen

theorem basis_0782_mem : f basis_0782 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0782 generator_09 basis_0732 (by decide) step_0782
  · exact hgen 9
  · exact basis_0732_mem S f hgen

theorem basis_0783_mem : f basis_0783 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0783 generator_10 basis_0732 (by decide) step_0783
  · exact hgen 10
  · exact basis_0732_mem S f hgen

theorem basis_0784_mem : f basis_0784 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0784 generator_03 basis_0733 (by decide) step_0784
  · exact hgen 3
  · exact basis_0733_mem S f hgen

theorem basis_0785_mem : f basis_0785 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0785 generator_03 basis_0734 (by decide) step_0785
  · exact hgen 3
  · exact basis_0734_mem S f hgen

theorem basis_0786_mem : f basis_0786 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0786 generator_03 basis_0735 (by decide) step_0786
  · exact hgen 3
  · exact basis_0735_mem S f hgen

theorem basis_0787_mem : f basis_0787 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0787 generator_04 basis_0735 (by decide) step_0787
  · exact hgen 4
  · exact basis_0735_mem S f hgen

theorem basis_0788_mem : f basis_0788 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0788 generator_09 basis_0735 (by decide) step_0788
  · exact hgen 9
  · exact basis_0735_mem S f hgen

theorem basis_0789_mem : f basis_0789 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0789 generator_10 basis_0735 (by decide) step_0789
  · exact hgen 10
  · exact basis_0735_mem S f hgen

theorem basis_0790_mem : f basis_0790 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0790 generator_03 basis_0736 (by decide) step_0790
  · exact hgen 3
  · exact basis_0736_mem S f hgen

theorem basis_0791_mem : f basis_0791 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0791 generator_03 basis_0737 (by decide) step_0791
  · exact hgen 3
  · exact basis_0737_mem S f hgen

theorem basis_0792_mem : f basis_0792 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0792 generator_03 basis_0738 (by decide) step_0792
  · exact hgen 3
  · exact basis_0738_mem S f hgen

theorem basis_0793_mem : f basis_0793 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0793 generator_03 basis_0739 (by decide) step_0793
  · exact hgen 3
  · exact basis_0739_mem S f hgen

theorem basis_0794_mem : f basis_0794 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0794 generator_03 basis_0741 (by decide) step_0794
  · exact hgen 3
  · exact basis_0741_mem S f hgen

theorem basis_0795_mem : f basis_0795 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0795 generator_03 basis_0742 (by decide) step_0795
  · exact hgen 3
  · exact basis_0742_mem S f hgen

theorem basis_0796_mem : f basis_0796 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0796 generator_03 basis_0744 (by decide) step_0796
  · exact hgen 3
  · exact basis_0744_mem S f hgen

theorem basis_0797_mem : f basis_0797 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0797 generator_03 basis_0745 (by decide) step_0797
  · exact hgen 3
  · exact basis_0745_mem S f hgen

theorem basis_0798_mem : f basis_0798 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0798 generator_03 basis_0746 (by decide) step_0798
  · exact hgen 3
  · exact basis_0746_mem S f hgen

theorem basis_0799_mem : f basis_0799 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0799 generator_03 basis_0747 (by decide) step_0799
  · exact hgen 3
  · exact basis_0747_mem S f hgen

theorem basis_0800_mem : f basis_0800 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0800 generator_03 basis_0748 (by decide) step_0800
  · exact hgen 3
  · exact basis_0748_mem S f hgen

theorem basis_0801_mem : f basis_0801 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0801 generator_09 basis_0748 (by decide) step_0801
  · exact hgen 9
  · exact basis_0748_mem S f hgen

theorem basis_0802_mem : f basis_0802 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0802 generator_03 basis_0749 (by decide) step_0802
  · exact hgen 3
  · exact basis_0749_mem S f hgen

theorem basis_0803_mem : f basis_0803 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0803 generator_08 basis_0749 (by decide) step_0803
  · exact hgen 8
  · exact basis_0749_mem S f hgen

theorem basis_0804_mem : f basis_0804 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0804 generator_03 basis_0750 (by decide) step_0804
  · exact hgen 3
  · exact basis_0750_mem S f hgen

theorem basis_0805_mem : f basis_0805 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0805 generator_03 basis_0751 (by decide) step_0805
  · exact hgen 3
  · exact basis_0751_mem S f hgen

theorem basis_0806_mem : f basis_0806 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0806 generator_08 basis_0751 (by decide) step_0806
  · exact hgen 8
  · exact basis_0751_mem S f hgen

theorem basis_0807_mem : f basis_0807 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0807 generator_03 basis_0752 (by decide) step_0807
  · exact hgen 3
  · exact basis_0752_mem S f hgen

theorem basis_0808_mem : f basis_0808 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0808 generator_08 basis_0752 (by decide) step_0808
  · exact hgen 8
  · exact basis_0752_mem S f hgen

theorem basis_0809_mem : f basis_0809 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0809 generator_03 basis_0753 (by decide) step_0809
  · exact hgen 3
  · exact basis_0753_mem S f hgen

theorem basis_0810_mem : f basis_0810 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0810 generator_08 basis_0753 (by decide) step_0810
  · exact hgen 8
  · exact basis_0753_mem S f hgen

theorem basis_0811_mem : f basis_0811 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0811 generator_03 basis_0754 (by decide) step_0811
  · exact hgen 3
  · exact basis_0754_mem S f hgen

theorem basis_0812_mem : f basis_0812 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0812 generator_03 basis_0755 (by decide) step_0812
  · exact hgen 3
  · exact basis_0755_mem S f hgen

theorem basis_0813_mem : f basis_0813 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0813 generator_03 basis_0756 (by decide) step_0813
  · exact hgen 3
  · exact basis_0756_mem S f hgen

theorem basis_0814_mem : f basis_0814 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0814 generator_08 basis_0756 (by decide) step_0814
  · exact hgen 8
  · exact basis_0756_mem S f hgen

theorem basis_0815_mem : f basis_0815 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0815 generator_03 basis_0757 (by decide) step_0815
  · exact hgen 3
  · exact basis_0757_mem S f hgen

theorem basis_0816_mem : f basis_0816 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0816 generator_03 basis_0758 (by decide) step_0816
  · exact hgen 3
  · exact basis_0758_mem S f hgen

theorem basis_0817_mem : f basis_0817 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0817 generator_03 basis_0759 (by decide) step_0817
  · exact hgen 3
  · exact basis_0759_mem S f hgen

theorem basis_0818_mem : f basis_0818 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0818 generator_04 basis_0759 (by decide) step_0818
  · exact hgen 4
  · exact basis_0759_mem S f hgen

theorem basis_0819_mem : f basis_0819 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0819 generator_09 basis_0759 (by decide) step_0819
  · exact hgen 9
  · exact basis_0759_mem S f hgen

theorem basis_0820_mem : f basis_0820 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0820 generator_10 basis_0759 (by decide) step_0820
  · exact hgen 10
  · exact basis_0759_mem S f hgen

theorem basis_0821_mem : f basis_0821 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0821 generator_03 basis_0761 (by decide) step_0821
  · exact hgen 3
  · exact basis_0761_mem S f hgen

theorem basis_0822_mem : f basis_0822 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0822 generator_03 basis_0762 (by decide) step_0822
  · exact hgen 3
  · exact basis_0762_mem S f hgen

theorem basis_0823_mem : f basis_0823 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0823 generator_03 basis_0763 (by decide) step_0823
  · exact hgen 3
  · exact basis_0763_mem S f hgen

theorem basis_0824_mem : f basis_0824 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0824 generator_03 basis_0764 (by decide) step_0824
  · exact hgen 3
  · exact basis_0764_mem S f hgen

theorem basis_0825_mem : f basis_0825 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0825 generator_03 basis_0765 (by decide) step_0825
  · exact hgen 3
  · exact basis_0765_mem S f hgen

theorem basis_0826_mem : f basis_0826 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0826 generator_08 basis_0765 (by decide) step_0826
  · exact hgen 8
  · exact basis_0765_mem S f hgen

theorem basis_0827_mem : f basis_0827 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0827 generator_00 basis_0770 (by decide) step_0827
  · exact hgen 0
  · exact basis_0770_mem S f hgen

theorem basis_0828_mem : f basis_0828 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0828 generator_00 basis_0771 (by decide) step_0828
  · exact hgen 0
  · exact basis_0771_mem S f hgen

theorem basis_0829_mem : f basis_0829 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0829 generator_01 basis_0827 (by decide) step_0829
  · exact hgen 1
  · exact basis_0827_mem S f hgen

theorem basis_0830_mem : f basis_0830 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0830 generator_10 basis_0827 (by decide) step_0830
  · exact hgen 10
  · exact basis_0827_mem S f hgen

theorem basis_0831_mem : f basis_0831 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0831 generator_01 basis_0828 (by decide) step_0831
  · exact hgen 1
  · exact basis_0828_mem S f hgen


end

end RecognitionPhysics.Derivation.Foundation.NativeRetainedPauliCertificate
