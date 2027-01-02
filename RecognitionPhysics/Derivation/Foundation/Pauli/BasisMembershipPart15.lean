import RecognitionPhysics.Derivation.Foundation.Pauli.BasisMembershipPart14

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

theorem basis_0960_mem : f basis_0960 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0960 generator_01 basis_0890 (by decide) step_0960
  · exact hgen 1
  · exact basis_0890_mem S f hgen

theorem basis_0961_mem : f basis_0961 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0961 generator_02 basis_0890 (by decide) step_0961
  · exact hgen 2
  · exact basis_0890_mem S f hgen

theorem basis_0962_mem : f basis_0962 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0962 generator_03 basis_0890 (by decide) step_0962
  · exact hgen 3
  · exact basis_0890_mem S f hgen

theorem basis_0963_mem : f basis_0963 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0963 generator_04 basis_0890 (by decide) step_0963
  · exact hgen 4
  · exact basis_0890_mem S f hgen

theorem basis_0964_mem : f basis_0964 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0964 generator_01 basis_0894 (by decide) step_0964
  · exact hgen 1
  · exact basis_0894_mem S f hgen

theorem basis_0965_mem : f basis_0965 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0965 generator_02 basis_0894 (by decide) step_0965
  · exact hgen 2
  · exact basis_0894_mem S f hgen

theorem basis_0966_mem : f basis_0966 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0966 generator_03 basis_0894 (by decide) step_0966
  · exact hgen 3
  · exact basis_0894_mem S f hgen

theorem basis_0967_mem : f basis_0967 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0967 generator_04 basis_0894 (by decide) step_0967
  · exact hgen 4
  · exact basis_0894_mem S f hgen

theorem basis_0968_mem : f basis_0968 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0968 generator_00 basis_0903 (by decide) step_0968
  · exact hgen 0
  · exact basis_0903_mem S f hgen

theorem basis_0969_mem : f basis_0969 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0969 generator_00 basis_0911 (by decide) step_0969
  · exact hgen 0
  · exact basis_0911_mem S f hgen

theorem basis_0970_mem : f basis_0970 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0970 generator_00 basis_0916 (by decide) step_0970
  · exact hgen 0
  · exact basis_0916_mem S f hgen

theorem basis_0971_mem : f basis_0971 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0971 generator_00 basis_0920 (by decide) step_0971
  · exact hgen 0
  · exact basis_0920_mem S f hgen

theorem basis_0972_mem : f basis_0972 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0972 generator_00 basis_0921 (by decide) step_0972
  · exact hgen 0
  · exact basis_0921_mem S f hgen

theorem basis_0973_mem : f basis_0973 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0973 generator_00 basis_0929 (by decide) step_0973
  · exact hgen 0
  · exact basis_0929_mem S f hgen

theorem basis_0974_mem : f basis_0974 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0974 generator_00 basis_0931 (by decide) step_0974
  · exact hgen 0
  · exact basis_0931_mem S f hgen

theorem basis_0975_mem : f basis_0975 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0975 generator_00 basis_0935 (by decide) step_0975
  · exact hgen 0
  · exact basis_0935_mem S f hgen

theorem basis_0976_mem : f basis_0976 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0976 generator_04 basis_0968 (by decide) step_0976
  · exact hgen 4
  · exact basis_0968_mem S f hgen

theorem basis_0977_mem : f basis_0977 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0977 generator_07 basis_0968 (by decide) step_0977
  · exact hgen 7
  · exact basis_0968_mem S f hgen

theorem basis_0978_mem : f basis_0978 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0978 generator_08 basis_0968 (by decide) step_0978
  · exact hgen 8
  · exact basis_0968_mem S f hgen

theorem basis_0979_mem : f basis_0979 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0979 generator_09 basis_0968 (by decide) step_0979
  · exact hgen 9
  · exact basis_0968_mem S f hgen

theorem basis_0980_mem : f basis_0980 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0980 generator_13 basis_0968 (by decide) step_0980
  · exact hgen 13
  · exact basis_0968_mem S f hgen

theorem basis_0981_mem : f basis_0981 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0981 generator_04 basis_0969 (by decide) step_0981
  · exact hgen 4
  · exact basis_0969_mem S f hgen

theorem basis_0982_mem : f basis_0982 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0982 generator_07 basis_0969 (by decide) step_0982
  · exact hgen 7
  · exact basis_0969_mem S f hgen

theorem basis_0983_mem : f basis_0983 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0983 generator_08 basis_0969 (by decide) step_0983
  · exact hgen 8
  · exact basis_0969_mem S f hgen

theorem basis_0984_mem : f basis_0984 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0984 generator_09 basis_0969 (by decide) step_0984
  · exact hgen 9
  · exact basis_0969_mem S f hgen

theorem basis_0985_mem : f basis_0985 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0985 generator_13 basis_0969 (by decide) step_0985
  · exact hgen 13
  · exact basis_0969_mem S f hgen

theorem basis_0986_mem : f basis_0986 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0986 generator_04 basis_0970 (by decide) step_0986
  · exact hgen 4
  · exact basis_0970_mem S f hgen

theorem basis_0987_mem : f basis_0987 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0987 generator_07 basis_0970 (by decide) step_0987
  · exact hgen 7
  · exact basis_0970_mem S f hgen

theorem basis_0988_mem : f basis_0988 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0988 generator_08 basis_0970 (by decide) step_0988
  · exact hgen 8
  · exact basis_0970_mem S f hgen

theorem basis_0989_mem : f basis_0989 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0989 generator_09 basis_0970 (by decide) step_0989
  · exact hgen 9
  · exact basis_0970_mem S f hgen

theorem basis_0990_mem : f basis_0990 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0990 generator_13 basis_0970 (by decide) step_0990
  · exact hgen 13
  · exact basis_0970_mem S f hgen

theorem basis_0991_mem : f basis_0991 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0991 generator_13 basis_0971 (by decide) step_0991
  · exact hgen 13
  · exact basis_0971_mem S f hgen

theorem basis_0992_mem : f basis_0992 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0992 generator_13 basis_0972 (by decide) step_0992
  · exact hgen 13
  · exact basis_0972_mem S f hgen

theorem basis_0993_mem : f basis_0993 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0993 generator_04 basis_0973 (by decide) step_0993
  · exact hgen 4
  · exact basis_0973_mem S f hgen

theorem basis_0994_mem : f basis_0994 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0994 generator_07 basis_0973 (by decide) step_0994
  · exact hgen 7
  · exact basis_0973_mem S f hgen

theorem basis_0995_mem : f basis_0995 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0995 generator_08 basis_0973 (by decide) step_0995
  · exact hgen 8
  · exact basis_0973_mem S f hgen

theorem basis_0996_mem : f basis_0996 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0996 generator_09 basis_0973 (by decide) step_0996
  · exact hgen 9
  · exact basis_0973_mem S f hgen

theorem basis_0997_mem : f basis_0997 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0997 generator_13 basis_0973 (by decide) step_0997
  · exact hgen 13
  · exact basis_0973_mem S f hgen

theorem basis_0998_mem : f basis_0998 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0998 generator_13 basis_0974 (by decide) step_0998
  · exact hgen 13
  · exact basis_0974_mem S f hgen

theorem basis_0999_mem : f basis_0999 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_0999 generator_13 basis_0975 (by decide) step_0999
  · exact hgen 13
  · exact basis_0975_mem S f hgen

theorem basis_1000_mem : f basis_1000 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_1000 generator_00 basis_0980 (by decide) step_1000
  · exact hgen 0
  · exact basis_0980_mem S f hgen

theorem basis_1001_mem : f basis_1001 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_1001 generator_00 basis_0985 (by decide) step_1001
  · exact hgen 0
  · exact basis_0985_mem S f hgen

theorem basis_1002_mem : f basis_1002 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_1002 generator_00 basis_0990 (by decide) step_1002
  · exact hgen 0
  · exact basis_0990_mem S f hgen

theorem basis_1003_mem : f basis_1003 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_1003 generator_00 basis_0991 (by decide) step_1003
  · exact hgen 0
  · exact basis_0991_mem S f hgen

theorem basis_1004_mem : f basis_1004 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_1004 generator_00 basis_0992 (by decide) step_1004
  · exact hgen 0
  · exact basis_0992_mem S f hgen

theorem basis_1005_mem : f basis_1005 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_1005 generator_00 basis_0997 (by decide) step_1005
  · exact hgen 0
  · exact basis_0997_mem S f hgen

theorem basis_1006_mem : f basis_1006 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_1006 generator_00 basis_0998 (by decide) step_1006
  · exact hgen 0
  · exact basis_0998_mem S f hgen

theorem basis_1007_mem : f basis_1007 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_1007 generator_00 basis_0999 (by decide) step_1007
  · exact hgen 0
  · exact basis_0999_mem S f hgen

theorem basis_1008_mem : f basis_1008 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_1008 generator_01 basis_1000 (by decide) step_1008
  · exact hgen 1
  · exact basis_1000_mem S f hgen

theorem basis_1009_mem : f basis_1009 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_1009 generator_02 basis_1000 (by decide) step_1009
  · exact hgen 2
  · exact basis_1000_mem S f hgen

theorem basis_1010_mem : f basis_1010 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_1010 generator_08 basis_1000 (by decide) step_1010
  · exact hgen 8
  · exact basis_1000_mem S f hgen

theorem basis_1011_mem : f basis_1011 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_1011 generator_09 basis_1000 (by decide) step_1011
  · exact hgen 9
  · exact basis_1000_mem S f hgen

theorem basis_1012_mem : f basis_1012 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_1012 generator_01 basis_1001 (by decide) step_1012
  · exact hgen 1
  · exact basis_1001_mem S f hgen

theorem basis_1013_mem : f basis_1013 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_1013 generator_02 basis_1001 (by decide) step_1013
  · exact hgen 2
  · exact basis_1001_mem S f hgen

theorem basis_1014_mem : f basis_1014 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_1014 generator_08 basis_1001 (by decide) step_1014
  · exact hgen 8
  · exact basis_1001_mem S f hgen

theorem basis_1015_mem : f basis_1015 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_1015 generator_09 basis_1001 (by decide) step_1015
  · exact hgen 9
  · exact basis_1001_mem S f hgen

theorem basis_1016_mem : f basis_1016 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_1016 generator_01 basis_1002 (by decide) step_1016
  · exact hgen 1
  · exact basis_1002_mem S f hgen

theorem basis_1017_mem : f basis_1017 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_1017 generator_02 basis_1002 (by decide) step_1017
  · exact hgen 2
  · exact basis_1002_mem S f hgen

theorem basis_1018_mem : f basis_1018 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_1018 generator_08 basis_1002 (by decide) step_1018
  · exact hgen 8
  · exact basis_1002_mem S f hgen

theorem basis_1019_mem : f basis_1019 ∈ S := by
  apply normalized_integer_product_mem S f 4 basis_1019 generator_09 basis_1002 (by decide) step_1019
  · exact hgen 9
  · exact basis_1002_mem S f hgen

theorem basis_1020_mem : f basis_1020 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_1020 generator_01 basis_1005 (by decide) step_1020
  · exact hgen 1
  · exact basis_1005_mem S f hgen

theorem basis_1021_mem : f basis_1021 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_1021 generator_02 basis_1005 (by decide) step_1021
  · exact hgen 2
  · exact basis_1005_mem S f hgen

theorem basis_1022_mem : f basis_1022 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_1022 generator_08 basis_1005 (by decide) step_1022
  · exact hgen 8
  · exact basis_1005_mem S f hgen

theorem basis_1023_mem : f basis_1023 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_1023 generator_09 basis_1005 (by decide) step_1023
  · exact hgen 9
  · exact basis_1005_mem S f hgen


end

end RecognitionPhysics.Derivation.Foundation.NativeRetainedPauliCertificate
