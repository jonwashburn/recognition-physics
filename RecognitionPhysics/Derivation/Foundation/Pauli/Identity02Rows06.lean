import RecognitionPhysics.Derivation.Foundation.Pauli.DirectTerms

namespace RecognitionPhysics.Derivation.Foundation.NativeRetainedPauliCertificate
open Matrix
open scoped BigOperators
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem identity_occupation_second_X_row_24 : ∀ j : Fin 16,
    ((24 : ℤ) • occupation_second_X) 1 8 j =
    ((terms_occupation_second_X.map (fun t => t.1 • basis t.2)).sum) 1 8 j := by
  rw [direct_terms_occupation_second_X]
  decide +kernel

theorem identity_occupation_second_X_row_25 : ∀ j : Fin 16,
    ((24 : ℤ) • occupation_second_X) 1 9 j =
    ((terms_occupation_second_X.map (fun t => t.1 • basis t.2)).sum) 1 9 j := by
  rw [direct_terms_occupation_second_X]
  decide +kernel

theorem identity_occupation_second_X_row_26 : ∀ j : Fin 16,
    ((24 : ℤ) • occupation_second_X) 1 10 j =
    ((terms_occupation_second_X.map (fun t => t.1 • basis t.2)).sum) 1 10 j := by
  rw [direct_terms_occupation_second_X]
  decide +kernel

theorem identity_occupation_second_X_row_27 : ∀ j : Fin 16,
    ((24 : ℤ) • occupation_second_X) 1 11 j =
    ((terms_occupation_second_X.map (fun t => t.1 • basis t.2)).sum) 1 11 j := by
  rw [direct_terms_occupation_second_X]
  decide +kernel


end RecognitionPhysics.Derivation.Foundation.NativeRetainedPauliCertificate
