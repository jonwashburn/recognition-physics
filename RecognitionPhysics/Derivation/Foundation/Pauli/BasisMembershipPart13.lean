import RecognitionPhysics.Derivation.Foundation.Pauli.BasisMembershipPart12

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

theorem basis_0832_mem : f basis_0832 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0832 generator_14 basis_0000 (by decide) step_0832
  · exact hgen 14
  · exact basis_0000_mem S f

theorem basis_0833_mem : f basis_0833 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0833 generator_14 basis_0001 (by decide) step_0833
  · exact hgen 14
  · exact basis_0001_mem S f hgen

theorem basis_0834_mem : f basis_0834 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0834 generator_14 basis_0004 (by decide) step_0834
  · exact hgen 14
  · exact basis_0004_mem S f hgen

theorem basis_0835_mem : f basis_0835 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0835 generator_14 basis_0006 (by decide) step_0835
  · exact hgen 14
  · exact basis_0006_mem S f hgen

theorem basis_0836_mem : f basis_0836 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0836 generator_14 basis_0018 (by decide) step_0836
  · exact hgen 14
  · exact basis_0018_mem S f hgen

theorem basis_0837_mem : f basis_0837 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0837 generator_14 basis_0020 (by decide) step_0837
  · exact hgen 14
  · exact basis_0020_mem S f hgen

theorem basis_0838_mem : f basis_0838 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0838 generator_14 basis_0022 (by decide) step_0838
  · exact hgen 14
  · exact basis_0022_mem S f hgen

theorem basis_0839_mem : f basis_0839 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0839 generator_14 basis_0023 (by decide) step_0839
  · exact hgen 14
  · exact basis_0023_mem S f hgen

theorem basis_0840_mem : f basis_0840 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0840 generator_14 basis_0040 (by decide) step_0840
  · exact hgen 14
  · exact basis_0040_mem S f hgen

theorem basis_0841_mem : f basis_0841 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0841 generator_14 basis_0065 (by decide) step_0841
  · exact hgen 14
  · exact basis_0065_mem S f hgen

theorem basis_0842_mem : f basis_0842 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0842 generator_14 basis_0068 (by decide) step_0842
  · exact hgen 14
  · exact basis_0068_mem S f hgen

theorem basis_0843_mem : f basis_0843 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0843 generator_14 basis_0074 (by decide) step_0843
  · exact hgen 14
  · exact basis_0074_mem S f hgen

theorem basis_0844_mem : f basis_0844 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0844 generator_14 basis_0104 (by decide) step_0844
  · exact hgen 14
  · exact basis_0104_mem S f hgen

theorem basis_0845_mem : f basis_0845 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0845 generator_14 basis_0202 (by decide) step_0845
  · exact hgen 14
  · exact basis_0202_mem S f hgen

theorem basis_0846_mem : f basis_0846 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0846 generator_14 basis_0219 (by decide) step_0846
  · exact hgen 14
  · exact basis_0219_mem S f hgen

theorem basis_0847_mem : f basis_0847 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0847 generator_14 basis_0233 (by decide) step_0847
  · exact hgen 14
  · exact basis_0233_mem S f hgen

theorem basis_0848_mem : f basis_0848 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0848 generator_14 basis_0281 (by decide) step_0848
  · exact hgen 14
  · exact basis_0281_mem S f hgen

theorem basis_0849_mem : f basis_0849 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0849 generator_14 basis_0282 (by decide) step_0849
  · exact hgen 14
  · exact basis_0282_mem S f hgen

theorem basis_0850_mem : f basis_0850 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0850 generator_14 basis_0285 (by decide) step_0850
  · exact hgen 14
  · exact basis_0285_mem S f hgen

theorem basis_0851_mem : f basis_0851 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0851 generator_14 basis_0286 (by decide) step_0851
  · exact hgen 14
  · exact basis_0286_mem S f hgen

theorem basis_0852_mem : f basis_0852 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0852 generator_14 basis_0295 (by decide) step_0852
  · exact hgen 14
  · exact basis_0295_mem S f hgen

theorem basis_0853_mem : f basis_0853 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0853 generator_14 basis_0300 (by decide) step_0853
  · exact hgen 14
  · exact basis_0300_mem S f hgen

theorem basis_0854_mem : f basis_0854 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0854 generator_14 basis_0304 (by decide) step_0854
  · exact hgen 14
  · exact basis_0304_mem S f hgen

theorem basis_0855_mem : f basis_0855 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0855 generator_14 basis_0306 (by decide) step_0855
  · exact hgen 14
  · exact basis_0306_mem S f hgen

theorem basis_0856_mem : f basis_0856 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0856 generator_14 basis_0728 (by decide) step_0856
  · exact hgen 14
  · exact basis_0728_mem S f hgen

theorem basis_0857_mem : f basis_0857 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0857 generator_14 basis_0732 (by decide) step_0857
  · exact hgen 14
  · exact basis_0732_mem S f hgen

theorem basis_0858_mem : f basis_0858 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0858 generator_14 basis_0735 (by decide) step_0858
  · exact hgen 14
  · exact basis_0735_mem S f hgen

theorem basis_0859_mem : f basis_0859 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0859 generator_14 basis_0740 (by decide) step_0859
  · exact hgen 14
  · exact basis_0740_mem S f hgen

theorem basis_0860_mem : f basis_0860 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0860 generator_14 basis_0743 (by decide) step_0860
  · exact hgen 14
  · exact basis_0743_mem S f hgen

theorem basis_0861_mem : f basis_0861 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0861 generator_14 basis_0748 (by decide) step_0861
  · exact hgen 14
  · exact basis_0748_mem S f hgen

theorem basis_0862_mem : f basis_0862 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0862 generator_14 basis_0759 (by decide) step_0862
  · exact hgen 14
  · exact basis_0759_mem S f hgen

theorem basis_0863_mem : f basis_0863 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0863 generator_14 basis_0760 (by decide) step_0863
  · exact hgen 14
  · exact basis_0760_mem S f hgen

theorem basis_0864_mem : f basis_0864 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0864 generator_00 basis_0832 (by decide) step_0864
  · exact hgen 0
  · exact basis_0832_mem S f hgen

theorem basis_0865_mem : f basis_0865 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0865 generator_00 basis_0833 (by decide) step_0865
  · exact hgen 0
  · exact basis_0833_mem S f hgen

theorem basis_0866_mem : f basis_0866 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0866 generator_00 basis_0834 (by decide) step_0866
  · exact hgen 0
  · exact basis_0834_mem S f hgen

theorem basis_0867_mem : f basis_0867 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0867 generator_00 basis_0835 (by decide) step_0867
  · exact hgen 0
  · exact basis_0835_mem S f hgen

theorem basis_0868_mem : f basis_0868 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0868 generator_00 basis_0836 (by decide) step_0868
  · exact hgen 0
  · exact basis_0836_mem S f hgen

theorem basis_0869_mem : f basis_0869 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0869 generator_00 basis_0837 (by decide) step_0869
  · exact hgen 0
  · exact basis_0837_mem S f hgen

theorem basis_0870_mem : f basis_0870 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0870 generator_00 basis_0838 (by decide) step_0870
  · exact hgen 0
  · exact basis_0838_mem S f hgen

theorem basis_0871_mem : f basis_0871 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0871 generator_00 basis_0839 (by decide) step_0871
  · exact hgen 0
  · exact basis_0839_mem S f hgen

theorem basis_0872_mem : f basis_0872 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0872 generator_00 basis_0840 (by decide) step_0872
  · exact hgen 0
  · exact basis_0840_mem S f hgen

theorem basis_0873_mem : f basis_0873 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0873 generator_00 basis_0841 (by decide) step_0873
  · exact hgen 0
  · exact basis_0841_mem S f hgen

theorem basis_0874_mem : f basis_0874 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0874 generator_00 basis_0842 (by decide) step_0874
  · exact hgen 0
  · exact basis_0842_mem S f hgen

theorem basis_0875_mem : f basis_0875 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0875 generator_00 basis_0843 (by decide) step_0875
  · exact hgen 0
  · exact basis_0843_mem S f hgen

theorem basis_0876_mem : f basis_0876 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0876 generator_00 basis_0844 (by decide) step_0876
  · exact hgen 0
  · exact basis_0844_mem S f hgen

theorem basis_0877_mem : f basis_0877 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0877 generator_00 basis_0845 (by decide) step_0877
  · exact hgen 0
  · exact basis_0845_mem S f hgen

theorem basis_0878_mem : f basis_0878 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0878 generator_00 basis_0846 (by decide) step_0878
  · exact hgen 0
  · exact basis_0846_mem S f hgen

theorem basis_0879_mem : f basis_0879 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0879 generator_00 basis_0847 (by decide) step_0879
  · exact hgen 0
  · exact basis_0847_mem S f hgen

theorem basis_0880_mem : f basis_0880 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0880 generator_00 basis_0848 (by decide) step_0880
  · exact hgen 0
  · exact basis_0848_mem S f hgen

theorem basis_0881_mem : f basis_0881 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0881 generator_00 basis_0849 (by decide) step_0881
  · exact hgen 0
  · exact basis_0849_mem S f hgen

theorem basis_0882_mem : f basis_0882 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0882 generator_00 basis_0850 (by decide) step_0882
  · exact hgen 0
  · exact basis_0850_mem S f hgen

theorem basis_0883_mem : f basis_0883 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0883 generator_00 basis_0851 (by decide) step_0883
  · exact hgen 0
  · exact basis_0851_mem S f hgen

theorem basis_0884_mem : f basis_0884 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0884 generator_00 basis_0852 (by decide) step_0884
  · exact hgen 0
  · exact basis_0852_mem S f hgen

theorem basis_0885_mem : f basis_0885 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0885 generator_00 basis_0853 (by decide) step_0885
  · exact hgen 0
  · exact basis_0853_mem S f hgen

theorem basis_0886_mem : f basis_0886 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0886 generator_00 basis_0854 (by decide) step_0886
  · exact hgen 0
  · exact basis_0854_mem S f hgen

theorem basis_0887_mem : f basis_0887 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0887 generator_00 basis_0855 (by decide) step_0887
  · exact hgen 0
  · exact basis_0855_mem S f hgen

theorem basis_0888_mem : f basis_0888 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0888 generator_00 basis_0856 (by decide) step_0888
  · exact hgen 0
  · exact basis_0856_mem S f hgen

theorem basis_0889_mem : f basis_0889 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0889 generator_00 basis_0857 (by decide) step_0889
  · exact hgen 0
  · exact basis_0857_mem S f hgen

theorem basis_0890_mem : f basis_0890 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0890 generator_00 basis_0858 (by decide) step_0890
  · exact hgen 0
  · exact basis_0858_mem S f hgen

theorem basis_0891_mem : f basis_0891 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0891 generator_00 basis_0859 (by decide) step_0891
  · exact hgen 0
  · exact basis_0859_mem S f hgen

theorem basis_0892_mem : f basis_0892 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0892 generator_00 basis_0860 (by decide) step_0892
  · exact hgen 0
  · exact basis_0860_mem S f hgen

theorem basis_0893_mem : f basis_0893 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0893 generator_00 basis_0861 (by decide) step_0893
  · exact hgen 0
  · exact basis_0861_mem S f hgen

theorem basis_0894_mem : f basis_0894 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0894 generator_00 basis_0862 (by decide) step_0894
  · exact hgen 0
  · exact basis_0862_mem S f hgen

theorem basis_0895_mem : f basis_0895 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0895 generator_00 basis_0863 (by decide) step_0895
  · exact hgen 0
  · exact basis_0863_mem S f hgen


end

end RecognitionPhysics.Derivation.Foundation.NativeRetainedPauliCertificate
