import RecognitionPhysics.Derivation.Foundation.Pauli.DirectTerms

namespace RecognitionPhysics.Derivation.Foundation.NativeRetainedPauliCertificate
open Matrix
open scoped BigOperators
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem identity_occupation_second_Z_row_08 : ∀ j : Fin 16,
    ((12 : ℤ) • occupation_second_Z) 0 8 j =
    ((terms_occupation_second_Z.map (fun t => t.1 • basis t.2)).sum) 0 8 j := by
  rw [direct_terms_occupation_second_Z]
  decide +kernel

theorem identity_occupation_second_Z_row_09 : ∀ j : Fin 16,
    ((12 : ℤ) • occupation_second_Z) 0 9 j =
    ((terms_occupation_second_Z.map (fun t => t.1 • basis t.2)).sum) 0 9 j := by
  rw [direct_terms_occupation_second_Z]
  decide +kernel

theorem identity_occupation_second_Z_row_10 : ∀ j : Fin 16,
    ((12 : ℤ) • occupation_second_Z) 0 10 j =
    ((terms_occupation_second_Z.map (fun t => t.1 • basis t.2)).sum) 0 10 j := by
  rw [direct_terms_occupation_second_Z]
  decide +kernel

theorem identity_occupation_second_Z_row_11 : ∀ j : Fin 16,
    ((12 : ℤ) • occupation_second_Z) 0 11 j =
    ((terms_occupation_second_Z.map (fun t => t.1 • basis t.2)).sum) 0 11 j := by
  rw [direct_terms_occupation_second_Z]
  decide +kernel


end RecognitionPhysics.Derivation.Foundation.NativeRetainedPauliCertificate
