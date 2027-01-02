import RecognitionPhysics.Derivation.Foundation.Pauli.MembershipTools
import RecognitionPhysics.Derivation.Foundation.Pauli.Steps0Part0
import RecognitionPhysics.Derivation.Foundation.Pauli.Steps0Part1
import RecognitionPhysics.Derivation.Foundation.Pauli.Steps0Part2
import RecognitionPhysics.Derivation.Foundation.Pauli.Steps0Part3
import RecognitionPhysics.Derivation.Foundation.Pauli.Steps1Part0
import RecognitionPhysics.Derivation.Foundation.Pauli.Steps1Part1
import RecognitionPhysics.Derivation.Foundation.Pauli.Steps1Part2
import RecognitionPhysics.Derivation.Foundation.Pauli.Steps1Part3
import RecognitionPhysics.Derivation.Foundation.Pauli.Steps2Part0
import RecognitionPhysics.Derivation.Foundation.Pauli.Steps2Part1
import RecognitionPhysics.Derivation.Foundation.Pauli.Steps2Part2
import RecognitionPhysics.Derivation.Foundation.Pauli.Steps2Part3
import RecognitionPhysics.Derivation.Foundation.Pauli.Steps3Part0
import RecognitionPhysics.Derivation.Foundation.Pauli.Steps3Part1
import RecognitionPhysics.Derivation.Foundation.Pauli.Steps3Part2
import RecognitionPhysics.Derivation.Foundation.Pauli.Steps3Part3
import RecognitionPhysics.Derivation.Foundation.Pauli.Steps4Part0
import RecognitionPhysics.Derivation.Foundation.Pauli.Steps4Part1
import RecognitionPhysics.Derivation.Foundation.Pauli.Steps4Part2
import RecognitionPhysics.Derivation.Foundation.Pauli.Steps4Part3
import RecognitionPhysics.Derivation.Foundation.Pauli.Steps5
import RecognitionPhysics.Derivation.Foundation.Pauli.Steps6
import RecognitionPhysics.Derivation.Foundation.Pauli.Steps7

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

theorem basis_0000_mem : f basis_0000 ∈ S := by
  rw [basis_zero, map_one]
  exact S.one_mem

include hgen

theorem basis_0001_mem : f basis_0001 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0001 generator_00 basis_0000 (by decide) step_0001
  · exact hgen 0
  · exact basis_0000_mem S f

theorem basis_0002_mem : f basis_0002 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0002 generator_01 basis_0000 (by decide) step_0002
  · exact hgen 1
  · exact basis_0000_mem S f

theorem basis_0003_mem : f basis_0003 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0003 generator_01 basis_0001 (by decide) step_0003
  · exact hgen 1
  · exact basis_0001_mem S f hgen

theorem basis_0004_mem : f basis_0004 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0004 generator_00 basis_0002 (by decide) step_0004
  · exact hgen 0
  · exact basis_0002_mem S f hgen

theorem basis_0005_mem : f basis_0005 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0005 generator_01 basis_0002 (by decide) step_0005
  · exact hgen 1
  · exact basis_0002_mem S f hgen

theorem basis_0006_mem : f basis_0006 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0006 generator_00 basis_0003 (by decide) step_0006
  · exact hgen 0
  · exact basis_0003_mem S f hgen

theorem basis_0007_mem : f basis_0007 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0007 generator_01 basis_0003 (by decide) step_0007
  · exact hgen 1
  · exact basis_0003_mem S f hgen

theorem basis_0008_mem : f basis_0008 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0008 generator_00 basis_0005 (by decide) step_0008
  · exact hgen 0
  · exact basis_0005_mem S f hgen

theorem basis_0009_mem : f basis_0009 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0009 generator_01 basis_0005 (by decide) step_0009
  · exact hgen 1
  · exact basis_0005_mem S f hgen

theorem basis_0010_mem : f basis_0010 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0010 generator_00 basis_0007 (by decide) step_0010
  · exact hgen 0
  · exact basis_0007_mem S f hgen

theorem basis_0011_mem : f basis_0011 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0011 generator_01 basis_0007 (by decide) step_0011
  · exact hgen 1
  · exact basis_0007_mem S f hgen

theorem basis_0012_mem : f basis_0012 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0012 generator_00 basis_0009 (by decide) step_0012
  · exact hgen 0
  · exact basis_0009_mem S f hgen

theorem basis_0013_mem : f basis_0013 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0013 generator_00 basis_0011 (by decide) step_0013
  · exact hgen 0
  · exact basis_0011_mem S f hgen

theorem basis_0014_mem : f basis_0014 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0014 generator_02 basis_0000 (by decide) step_0014
  · exact hgen 2
  · exact basis_0000_mem S f

theorem basis_0015_mem : f basis_0015 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0015 generator_02 basis_0001 (by decide) step_0015
  · exact hgen 2
  · exact basis_0001_mem S f hgen

theorem basis_0016_mem : f basis_0016 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0016 generator_02 basis_0002 (by decide) step_0016
  · exact hgen 2
  · exact basis_0002_mem S f hgen

theorem basis_0017_mem : f basis_0017 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0017 generator_02 basis_0003 (by decide) step_0017
  · exact hgen 2
  · exact basis_0003_mem S f hgen

theorem basis_0018_mem : f basis_0018 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0018 generator_00 basis_0014 (by decide) step_0018
  · exact hgen 0
  · exact basis_0014_mem S f hgen

theorem basis_0019_mem : f basis_0019 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0019 generator_02 basis_0014 (by decide) step_0019
  · exact hgen 2
  · exact basis_0014_mem S f hgen

theorem basis_0020_mem : f basis_0020 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0020 generator_00 basis_0015 (by decide) step_0020
  · exact hgen 0
  · exact basis_0015_mem S f hgen

theorem basis_0021_mem : f basis_0021 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0021 generator_02 basis_0015 (by decide) step_0021
  · exact hgen 2
  · exact basis_0015_mem S f hgen

theorem basis_0022_mem : f basis_0022 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0022 generator_00 basis_0016 (by decide) step_0022
  · exact hgen 0
  · exact basis_0016_mem S f hgen

theorem basis_0023_mem : f basis_0023 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0023 generator_00 basis_0017 (by decide) step_0023
  · exact hgen 0
  · exact basis_0017_mem S f hgen

theorem basis_0024_mem : f basis_0024 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0024 generator_00 basis_0019 (by decide) step_0024
  · exact hgen 0
  · exact basis_0019_mem S f hgen

theorem basis_0025_mem : f basis_0025 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0025 generator_00 basis_0021 (by decide) step_0025
  · exact hgen 0
  · exact basis_0021_mem S f hgen

theorem basis_0026_mem : f basis_0026 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0026 generator_03 basis_0000 (by decide) step_0026
  · exact hgen 3
  · exact basis_0000_mem S f

theorem basis_0027_mem : f basis_0027 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0027 generator_03 basis_0001 (by decide) step_0027
  · exact hgen 3
  · exact basis_0001_mem S f hgen

theorem basis_0028_mem : f basis_0028 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0028 generator_03 basis_0004 (by decide) step_0028
  · exact hgen 3
  · exact basis_0004_mem S f hgen

theorem basis_0029_mem : f basis_0029 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0029 generator_03 basis_0006 (by decide) step_0029
  · exact hgen 3
  · exact basis_0006_mem S f hgen

theorem basis_0030_mem : f basis_0030 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0030 generator_03 basis_0008 (by decide) step_0030
  · exact hgen 3
  · exact basis_0008_mem S f hgen

theorem basis_0031_mem : f basis_0031 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0031 generator_03 basis_0010 (by decide) step_0031
  · exact hgen 3
  · exact basis_0010_mem S f hgen

theorem basis_0032_mem : f basis_0032 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0032 generator_03 basis_0012 (by decide) step_0032
  · exact hgen 3
  · exact basis_0012_mem S f hgen

theorem basis_0033_mem : f basis_0033 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0033 generator_03 basis_0013 (by decide) step_0033
  · exact hgen 3
  · exact basis_0013_mem S f hgen

theorem basis_0034_mem : f basis_0034 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0034 generator_03 basis_0018 (by decide) step_0034
  · exact hgen 3
  · exact basis_0018_mem S f hgen

theorem basis_0035_mem : f basis_0035 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0035 generator_03 basis_0020 (by decide) step_0035
  · exact hgen 3
  · exact basis_0020_mem S f hgen

theorem basis_0036_mem : f basis_0036 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0036 generator_03 basis_0022 (by decide) step_0036
  · exact hgen 3
  · exact basis_0022_mem S f hgen

theorem basis_0037_mem : f basis_0037 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0037 generator_03 basis_0023 (by decide) step_0037
  · exact hgen 3
  · exact basis_0023_mem S f hgen

theorem basis_0038_mem : f basis_0038 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0038 generator_03 basis_0024 (by decide) step_0038
  · exact hgen 3
  · exact basis_0024_mem S f hgen

theorem basis_0039_mem : f basis_0039 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0039 generator_03 basis_0025 (by decide) step_0039
  · exact hgen 3
  · exact basis_0025_mem S f hgen

theorem basis_0040_mem : f basis_0040 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0040 generator_00 basis_0026 (by decide) step_0040
  · exact hgen 0
  · exact basis_0026_mem S f hgen

theorem basis_0041_mem : f basis_0041 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0041 generator_03 basis_0026 (by decide) step_0041
  · exact hgen 3
  · exact basis_0026_mem S f hgen

theorem basis_0042_mem : f basis_0042 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0042 generator_00 basis_0027 (by decide) step_0042
  · exact hgen 0
  · exact basis_0027_mem S f hgen

theorem basis_0043_mem : f basis_0043 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0043 generator_03 basis_0027 (by decide) step_0043
  · exact hgen 3
  · exact basis_0027_mem S f hgen

theorem basis_0044_mem : f basis_0044 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0044 generator_00 basis_0028 (by decide) step_0044
  · exact hgen 0
  · exact basis_0028_mem S f hgen

theorem basis_0045_mem : f basis_0045 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0045 generator_00 basis_0029 (by decide) step_0045
  · exact hgen 0
  · exact basis_0029_mem S f hgen

theorem basis_0046_mem : f basis_0046 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0046 generator_00 basis_0030 (by decide) step_0046
  · exact hgen 0
  · exact basis_0030_mem S f hgen

theorem basis_0047_mem : f basis_0047 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0047 generator_00 basis_0031 (by decide) step_0047
  · exact hgen 0
  · exact basis_0031_mem S f hgen

theorem basis_0048_mem : f basis_0048 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0048 generator_00 basis_0034 (by decide) step_0048
  · exact hgen 0
  · exact basis_0034_mem S f hgen

theorem basis_0049_mem : f basis_0049 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0049 generator_00 basis_0035 (by decide) step_0049
  · exact hgen 0
  · exact basis_0035_mem S f hgen

theorem basis_0050_mem : f basis_0050 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0050 generator_00 basis_0036 (by decide) step_0050
  · exact hgen 0
  · exact basis_0036_mem S f hgen

theorem basis_0051_mem : f basis_0051 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0051 generator_00 basis_0037 (by decide) step_0051
  · exact hgen 0
  · exact basis_0037_mem S f hgen

theorem basis_0052_mem : f basis_0052 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0052 generator_01 basis_0040 (by decide) step_0052
  · exact hgen 1
  · exact basis_0040_mem S f hgen

theorem basis_0053_mem : f basis_0053 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0053 generator_02 basis_0040 (by decide) step_0053
  · exact hgen 2
  · exact basis_0040_mem S f hgen

theorem basis_0054_mem : f basis_0054 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0054 generator_00 basis_0041 (by decide) step_0054
  · exact hgen 0
  · exact basis_0041_mem S f hgen

theorem basis_0055_mem : f basis_0055 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0055 generator_03 basis_0041 (by decide) step_0055
  · exact hgen 3
  · exact basis_0041_mem S f hgen

theorem basis_0056_mem : f basis_0056 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0056 generator_01 basis_0042 (by decide) step_0056
  · exact hgen 1
  · exact basis_0042_mem S f hgen

theorem basis_0057_mem : f basis_0057 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0057 generator_02 basis_0042 (by decide) step_0057
  · exact hgen 2
  · exact basis_0042_mem S f hgen

theorem basis_0058_mem : f basis_0058 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0058 generator_00 basis_0043 (by decide) step_0058
  · exact hgen 0
  · exact basis_0043_mem S f hgen

theorem basis_0059_mem : f basis_0059 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0059 generator_01 basis_0044 (by decide) step_0059
  · exact hgen 1
  · exact basis_0044_mem S f hgen

theorem basis_0060_mem : f basis_0060 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0060 generator_02 basis_0044 (by decide) step_0060
  · exact hgen 2
  · exact basis_0044_mem S f hgen

theorem basis_0061_mem : f basis_0061 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0061 generator_01 basis_0045 (by decide) step_0061
  · exact hgen 1
  · exact basis_0045_mem S f hgen

theorem basis_0062_mem : f basis_0062 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0062 generator_02 basis_0045 (by decide) step_0062
  · exact hgen 2
  · exact basis_0045_mem S f hgen

theorem basis_0063_mem : f basis_0063 ∈ S := by
  apply normalized_integer_product_mem S f 1 basis_0063 generator_01 basis_0046 (by decide) step_0063
  · exact hgen 1
  · exact basis_0046_mem S f hgen


end

end RecognitionPhysics.Derivation.Foundation.NativeRetainedPauliCertificate
