import RecognitionPhysics.Derivation.Foundation.Pauli.Data

namespace RecognitionPhysics.Derivation.Foundation.NativeRetainedPauliCertificate
open Matrix
open scoped BigOperators
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem basis_zero : basis_0000 = 1 := by decide +kernel

theorem step_0001 : (1 : ℤ) • basis_0001 = generator_00 * basis_0000 := by
  decide +kernel

theorem step_0002 : (1 : ℤ) • basis_0002 = generator_01 * basis_0000 := by
  decide +kernel

theorem step_0003 : (1 : ℤ) • basis_0003 = generator_01 * basis_0001 := by
  decide +kernel

theorem step_0004 : (1 : ℤ) • basis_0004 = generator_00 * basis_0002 := by
  decide +kernel

theorem step_0005 : (1 : ℤ) • basis_0005 = generator_01 * basis_0002 := by
  decide +kernel

theorem step_0006 : (1 : ℤ) • basis_0006 = generator_00 * basis_0003 := by
  decide +kernel

theorem step_0007 : (1 : ℤ) • basis_0007 = generator_01 * basis_0003 := by
  decide +kernel

theorem step_0008 : (1 : ℤ) • basis_0008 = generator_00 * basis_0005 := by
  decide +kernel

theorem step_0009 : (1 : ℤ) • basis_0009 = generator_01 * basis_0005 := by
  decide +kernel

theorem step_0010 : (1 : ℤ) • basis_0010 = generator_00 * basis_0007 := by
  decide +kernel

theorem step_0011 : (1 : ℤ) • basis_0011 = generator_01 * basis_0007 := by
  decide +kernel

theorem step_0012 : (1 : ℤ) • basis_0012 = generator_00 * basis_0009 := by
  decide +kernel

theorem step_0013 : (1 : ℤ) • basis_0013 = generator_00 * basis_0011 := by
  decide +kernel

theorem step_0014 : (1 : ℤ) • basis_0014 = generator_02 * basis_0000 := by
  decide +kernel

theorem step_0015 : (1 : ℤ) • basis_0015 = generator_02 * basis_0001 := by
  decide +kernel

theorem step_0016 : (1 : ℤ) • basis_0016 = generator_02 * basis_0002 := by
  decide +kernel

theorem step_0017 : (1 : ℤ) • basis_0017 = generator_02 * basis_0003 := by
  decide +kernel

theorem step_0018 : (1 : ℤ) • basis_0018 = generator_00 * basis_0014 := by
  decide +kernel

theorem step_0019 : (1 : ℤ) • basis_0019 = generator_02 * basis_0014 := by
  decide +kernel

theorem step_0020 : (1 : ℤ) • basis_0020 = generator_00 * basis_0015 := by
  decide +kernel

theorem step_0021 : (1 : ℤ) • basis_0021 = generator_02 * basis_0015 := by
  decide +kernel

theorem step_0022 : (1 : ℤ) • basis_0022 = generator_00 * basis_0016 := by
  decide +kernel

theorem step_0023 : (1 : ℤ) • basis_0023 = generator_00 * basis_0017 := by
  decide +kernel

theorem step_0024 : (1 : ℤ) • basis_0024 = generator_00 * basis_0019 := by
  decide +kernel

theorem step_0025 : (1 : ℤ) • basis_0025 = generator_00 * basis_0021 := by
  decide +kernel

theorem step_0026 : (1 : ℤ) • basis_0026 = generator_03 * basis_0000 := by
  decide +kernel

theorem step_0027 : (1 : ℤ) • basis_0027 = generator_03 * basis_0001 := by
  decide +kernel

theorem step_0028 : (1 : ℤ) • basis_0028 = generator_03 * basis_0004 := by
  decide +kernel

theorem step_0029 : (1 : ℤ) • basis_0029 = generator_03 * basis_0006 := by
  decide +kernel

theorem step_0030 : (1 : ℤ) • basis_0030 = generator_03 * basis_0008 := by
  decide +kernel

theorem step_0031 : (1 : ℤ) • basis_0031 = generator_03 * basis_0010 := by
  decide +kernel

end RecognitionPhysics.Derivation.Foundation.NativeRetainedPauliCertificate
