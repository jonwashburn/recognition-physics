import RecognitionPhysics.Derivation.Foundation.Pauli.DirectTerms

namespace RecognitionPhysics.Derivation.Foundation.NativeRetainedPauliCertificate
open Matrix
open scoped BigOperators
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem identity_occupation_second_Z_row_00 : ∀ j : Fin 16,
    ((12 : ℤ) • occupation_second_Z) 0 0 j =
    ((terms_occupation_second_Z.map (fun t => t.1 • basis t.2)).sum) 0 0 j := by
  rw [direct_terms_occupation_second_Z]
  decide +kernel

theorem identity_occupation_second_Z_row_01 : ∀ j : Fin 16,
    ((12 : ℤ) • occupation_second_Z) 0 1 j =
    ((terms_occupation_second_Z.map (fun t => t.1 • basis t.2)).sum) 0 1 j := by
  rw [direct_terms_occupation_second_Z]
  decide +kernel

theorem identity_occupation_second_Z_row_02 : ∀ j : Fin 16,
    ((12 : ℤ) • occupation_second_Z) 0 2 j =
    ((terms_occupation_second_Z.map (fun t => t.1 • basis t.2)).sum) 0 2 j := by
  rw [direct_terms_occupation_second_Z]
  decide +kernel

theorem identity_occupation_second_Z_row_03 : ∀ j : Fin 16,
    ((12 : ℤ) • occupation_second_Z) 0 3 j =
    ((terms_occupation_second_Z.map (fun t => t.1 • basis t.2)).sum) 0 3 j := by
  rw [direct_terms_occupation_second_Z]
  decide +kernel


end RecognitionPhysics.Derivation.Foundation.NativeRetainedPauliCertificate
