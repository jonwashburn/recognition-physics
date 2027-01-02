import RecognitionPhysics.Derivation.Foundation.Pauli.DirectTerms

namespace RecognitionPhysics.Derivation.Foundation.NativeRetainedPauliCertificate
open Matrix
open scoped BigOperators
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem identity_occupation_second_Z_row_04 : ∀ j : Fin 16,
    ((12 : ℤ) • occupation_second_Z) 0 4 j =
    ((terms_occupation_second_Z.map (fun t => t.1 • basis t.2)).sum) 0 4 j := by
  rw [direct_terms_occupation_second_Z]
  decide +kernel

theorem identity_occupation_second_Z_row_05 : ∀ j : Fin 16,
    ((12 : ℤ) • occupation_second_Z) 0 5 j =
    ((terms_occupation_second_Z.map (fun t => t.1 • basis t.2)).sum) 0 5 j := by
  rw [direct_terms_occupation_second_Z]
  decide +kernel

theorem identity_occupation_second_Z_row_06 : ∀ j : Fin 16,
    ((12 : ℤ) • occupation_second_Z) 0 6 j =
    ((terms_occupation_second_Z.map (fun t => t.1 • basis t.2)).sum) 0 6 j := by
  rw [direct_terms_occupation_second_Z]
  decide +kernel

theorem identity_occupation_second_Z_row_07 : ∀ j : Fin 16,
    ((12 : ℤ) • occupation_second_Z) 0 7 j =
    ((terms_occupation_second_Z.map (fun t => t.1 • basis t.2)).sum) 0 7 j := by
  rw [direct_terms_occupation_second_Z]
  decide +kernel


end RecognitionPhysics.Derivation.Foundation.NativeRetainedPauliCertificate
