import RecognitionPhysics.Derivation.Foundation.Pauli.DirectTerms

namespace RecognitionPhysics.Derivation.Foundation.NativeRetainedPauliCertificate
open Matrix
open scoped BigOperators
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem identity_occupation_second_X_row_28 : ∀ j : Fin 16,
    ((24 : ℤ) • occupation_second_X) 1 12 j =
    ((terms_occupation_second_X.map (fun t => t.1 • basis t.2)).sum) 1 12 j := by
  rw [direct_terms_occupation_second_X]
  decide +kernel

theorem identity_occupation_second_X_row_29 : ∀ j : Fin 16,
    ((24 : ℤ) • occupation_second_X) 1 13 j =
    ((terms_occupation_second_X.map (fun t => t.1 • basis t.2)).sum) 1 13 j := by
  rw [direct_terms_occupation_second_X]
  decide +kernel

theorem identity_occupation_second_X_row_30 : ∀ j : Fin 16,
    ((24 : ℤ) • occupation_second_X) 1 14 j =
    ((terms_occupation_second_X.map (fun t => t.1 • basis t.2)).sum) 1 14 j := by
  rw [direct_terms_occupation_second_X]
  decide +kernel

theorem identity_occupation_second_X_row_31 : ∀ j : Fin 16,
    ((24 : ℤ) • occupation_second_X) 1 15 j =
    ((terms_occupation_second_X.map (fun t => t.1 • basis t.2)).sum) 1 15 j := by
  rw [direct_terms_occupation_second_X]
  decide +kernel


end RecognitionPhysics.Derivation.Foundation.NativeRetainedPauliCertificate
