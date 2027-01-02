import RecognitionPhysics.Derivation.Foundation.Pauli.BasisMembershipPart13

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

theorem basis_0896_mem : f basis_0896 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0896 generator_01 basis_0864 (by decide) step_0896
  · exact hgen 1
  · exact basis_0864_mem S f hgen

theorem basis_0897_mem : f basis_0897 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0897 generator_02 basis_0864 (by decide) step_0897
  · exact hgen 2
  · exact basis_0864_mem S f hgen

theorem basis_0898_mem : f basis_0898 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0898 generator_03 basis_0864 (by decide) step_0898
  · exact hgen 3
  · exact basis_0864_mem S f hgen

theorem basis_0899_mem : f basis_0899 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0899 generator_04 basis_0864 (by decide) step_0899
  · exact hgen 4
  · exact basis_0864_mem S f hgen

theorem basis_0900_mem : f basis_0900 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0900 generator_05 basis_0864 (by decide) step_0900
  · exact hgen 5
  · exact basis_0864_mem S f hgen

theorem basis_0901_mem : f basis_0901 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0901 generator_10 basis_0864 (by decide) step_0901
  · exact hgen 10
  · exact basis_0864_mem S f hgen

theorem basis_0902_mem : f basis_0902 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0902 generator_11 basis_0864 (by decide) step_0902
  · exact hgen 11
  · exact basis_0864_mem S f hgen

theorem basis_0903_mem : f basis_0903 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0903 generator_12 basis_0864 (by decide) step_0903
  · exact hgen 12
  · exact basis_0864_mem S f hgen

theorem basis_0904_mem : f basis_0904 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0904 generator_01 basis_0865 (by decide) step_0904
  · exact hgen 1
  · exact basis_0865_mem S f hgen

theorem basis_0905_mem : f basis_0905 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0905 generator_02 basis_0865 (by decide) step_0905
  · exact hgen 2
  · exact basis_0865_mem S f hgen

theorem basis_0906_mem : f basis_0906 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0906 generator_03 basis_0865 (by decide) step_0906
  · exact hgen 3
  · exact basis_0865_mem S f hgen

theorem basis_0907_mem : f basis_0907 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0907 generator_04 basis_0865 (by decide) step_0907
  · exact hgen 4
  · exact basis_0865_mem S f hgen

theorem basis_0908_mem : f basis_0908 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0908 generator_05 basis_0865 (by decide) step_0908
  · exact hgen 5
  · exact basis_0865_mem S f hgen

theorem basis_0909_mem : f basis_0909 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0909 generator_10 basis_0865 (by decide) step_0909
  · exact hgen 10
  · exact basis_0865_mem S f hgen

theorem basis_0910_mem : f basis_0910 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0910 generator_11 basis_0865 (by decide) step_0910
  · exact hgen 11
  · exact basis_0865_mem S f hgen

theorem basis_0911_mem : f basis_0911 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0911 generator_12 basis_0865 (by decide) step_0911
  · exact hgen 12
  · exact basis_0865_mem S f hgen

theorem basis_0912_mem : f basis_0912 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0912 generator_02 basis_0866 (by decide) step_0912
  · exact hgen 2
  · exact basis_0866_mem S f hgen

theorem basis_0913_mem : f basis_0913 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0913 generator_03 basis_0866 (by decide) step_0913
  · exact hgen 3
  · exact basis_0866_mem S f hgen

theorem basis_0914_mem : f basis_0914 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0914 generator_04 basis_0866 (by decide) step_0914
  · exact hgen 4
  · exact basis_0866_mem S f hgen

theorem basis_0915_mem : f basis_0915 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0915 generator_05 basis_0866 (by decide) step_0915
  · exact hgen 5
  · exact basis_0866_mem S f hgen

theorem basis_0916_mem : f basis_0916 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0916 generator_12 basis_0866 (by decide) step_0916
  · exact hgen 12
  · exact basis_0866_mem S f hgen

theorem basis_0917_mem : f basis_0917 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0917 generator_02 basis_0867 (by decide) step_0917
  · exact hgen 2
  · exact basis_0867_mem S f hgen

theorem basis_0918_mem : f basis_0918 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0918 generator_01 basis_0868 (by decide) step_0918
  · exact hgen 1
  · exact basis_0868_mem S f hgen

theorem basis_0919_mem : f basis_0919 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0919 generator_03 basis_0868 (by decide) step_0919
  · exact hgen 3
  · exact basis_0868_mem S f hgen

theorem basis_0920_mem : f basis_0920 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0920 generator_12 basis_0868 (by decide) step_0920
  · exact hgen 12
  · exact basis_0868_mem S f hgen

theorem basis_0921_mem : f basis_0921 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0921 generator_12 basis_0869 (by decide) step_0921
  · exact hgen 12
  · exact basis_0869_mem S f hgen

theorem basis_0922_mem : f basis_0922 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0922 generator_01 basis_0872 (by decide) step_0922
  · exact hgen 1
  · exact basis_0872_mem S f hgen

theorem basis_0923_mem : f basis_0923 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0923 generator_02 basis_0872 (by decide) step_0923
  · exact hgen 2
  · exact basis_0872_mem S f hgen

theorem basis_0924_mem : f basis_0924 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0924 generator_03 basis_0872 (by decide) step_0924
  · exact hgen 3
  · exact basis_0872_mem S f hgen

theorem basis_0925_mem : f basis_0925 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0925 generator_04 basis_0872 (by decide) step_0925
  · exact hgen 4
  · exact basis_0872_mem S f hgen

theorem basis_0926_mem : f basis_0926 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0926 generator_05 basis_0872 (by decide) step_0926
  · exact hgen 5
  · exact basis_0872_mem S f hgen

theorem basis_0927_mem : f basis_0927 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0927 generator_10 basis_0872 (by decide) step_0927
  · exact hgen 10
  · exact basis_0872_mem S f hgen

theorem basis_0928_mem : f basis_0928 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0928 generator_11 basis_0872 (by decide) step_0928
  · exact hgen 11
  · exact basis_0872_mem S f hgen

theorem basis_0929_mem : f basis_0929 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0929 generator_12 basis_0872 (by decide) step_0929
  · exact hgen 12
  · exact basis_0872_mem S f hgen

theorem basis_0930_mem : f basis_0930 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0930 generator_02 basis_0873 (by decide) step_0930
  · exact hgen 2
  · exact basis_0873_mem S f hgen

theorem basis_0931_mem : f basis_0931 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0931 generator_12 basis_0874 (by decide) step_0931
  · exact hgen 12
  · exact basis_0874_mem S f hgen

theorem basis_0932_mem : f basis_0932 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0932 generator_01 basis_0876 (by decide) step_0932
  · exact hgen 1
  · exact basis_0876_mem S f hgen

theorem basis_0933_mem : f basis_0933 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0933 generator_03 basis_0876 (by decide) step_0933
  · exact hgen 3
  · exact basis_0876_mem S f hgen

theorem basis_0934_mem : f basis_0934 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0934 generator_01 basis_0877 (by decide) step_0934
  · exact hgen 1
  · exact basis_0877_mem S f hgen

theorem basis_0935_mem : f basis_0935 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0935 generator_12 basis_0877 (by decide) step_0935
  · exact hgen 12
  · exact basis_0877_mem S f hgen

theorem basis_0936_mem : f basis_0936 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0936 generator_01 basis_0880 (by decide) step_0936
  · exact hgen 1
  · exact basis_0880_mem S f hgen

theorem basis_0937_mem : f basis_0937 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0937 generator_02 basis_0880 (by decide) step_0937
  · exact hgen 2
  · exact basis_0880_mem S f hgen

theorem basis_0938_mem : f basis_0938 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0938 generator_03 basis_0880 (by decide) step_0938
  · exact hgen 3
  · exact basis_0880_mem S f hgen

theorem basis_0939_mem : f basis_0939 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0939 generator_04 basis_0880 (by decide) step_0939
  · exact hgen 4
  · exact basis_0880_mem S f hgen

theorem basis_0940_mem : f basis_0940 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0940 generator_01 basis_0881 (by decide) step_0940
  · exact hgen 1
  · exact basis_0881_mem S f hgen

theorem basis_0941_mem : f basis_0941 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0941 generator_02 basis_0881 (by decide) step_0941
  · exact hgen 2
  · exact basis_0881_mem S f hgen

theorem basis_0942_mem : f basis_0942 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0942 generator_03 basis_0881 (by decide) step_0942
  · exact hgen 3
  · exact basis_0881_mem S f hgen

theorem basis_0943_mem : f basis_0943 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0943 generator_04 basis_0881 (by decide) step_0943
  · exact hgen 4
  · exact basis_0881_mem S f hgen

theorem basis_0944_mem : f basis_0944 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0944 generator_01 basis_0884 (by decide) step_0944
  · exact hgen 1
  · exact basis_0884_mem S f hgen

theorem basis_0945_mem : f basis_0945 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0945 generator_03 basis_0884 (by decide) step_0945
  · exact hgen 3
  · exact basis_0884_mem S f hgen

theorem basis_0946_mem : f basis_0946 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0946 generator_01 basis_0885 (by decide) step_0946
  · exact hgen 1
  · exact basis_0885_mem S f hgen

theorem basis_0947_mem : f basis_0947 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0947 generator_03 basis_0885 (by decide) step_0947
  · exact hgen 3
  · exact basis_0885_mem S f hgen

theorem basis_0948_mem : f basis_0948 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0948 generator_01 basis_0886 (by decide) step_0948
  · exact hgen 1
  · exact basis_0886_mem S f hgen

theorem basis_0949_mem : f basis_0949 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0949 generator_02 basis_0886 (by decide) step_0949
  · exact hgen 2
  · exact basis_0886_mem S f hgen

theorem basis_0950_mem : f basis_0950 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0950 generator_03 basis_0886 (by decide) step_0950
  · exact hgen 3
  · exact basis_0886_mem S f hgen

theorem basis_0951_mem : f basis_0951 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0951 generator_04 basis_0886 (by decide) step_0951
  · exact hgen 4
  · exact basis_0886_mem S f hgen

theorem basis_0952_mem : f basis_0952 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0952 generator_01 basis_0888 (by decide) step_0952
  · exact hgen 1
  · exact basis_0888_mem S f hgen

theorem basis_0953_mem : f basis_0953 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0953 generator_02 basis_0888 (by decide) step_0953
  · exact hgen 2
  · exact basis_0888_mem S f hgen

theorem basis_0954_mem : f basis_0954 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0954 generator_03 basis_0888 (by decide) step_0954
  · exact hgen 3
  · exact basis_0888_mem S f hgen

theorem basis_0955_mem : f basis_0955 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0955 generator_04 basis_0888 (by decide) step_0955
  · exact hgen 4
  · exact basis_0888_mem S f hgen

theorem basis_0956_mem : f basis_0956 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0956 generator_01 basis_0889 (by decide) step_0956
  · exact hgen 1
  · exact basis_0889_mem S f hgen

theorem basis_0957_mem : f basis_0957 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0957 generator_02 basis_0889 (by decide) step_0957
  · exact hgen 2
  · exact basis_0889_mem S f hgen

theorem basis_0958_mem : f basis_0958 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0958 generator_03 basis_0889 (by decide) step_0958
  · exact hgen 3
  · exact basis_0889_mem S f hgen

theorem basis_0959_mem : f basis_0959 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0959 generator_04 basis_0889 (by decide) step_0959
  · exact hgen 4
  · exact basis_0889_mem S f hgen


end

end RecognitionPhysics.Derivation.Foundation.NativeRetainedPauliCertificate
