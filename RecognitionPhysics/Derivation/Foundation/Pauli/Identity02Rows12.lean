import RecognitionPhysics.Derivation.Foundation.Pauli.DirectTerms

namespace RecognitionPhysics.Derivation.Foundation.NativeRetainedPauliCertificate
open Matrix
open scoped BigOperators
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem identity_occupation_second_X_row_48 : ∀ j : Fin 16,
    ((24 : ℤ) • occupation_second_X) 3 0 j =
    ((terms_occupation_second_X.map (fun t => t.1 • basis t.2)).sum) 3 0 j := by
  rw [direct_terms_occupation_second_X]
  decide +kernel

theorem identity_occupation_second_X_row_49 : ∀ j : Fin 16,
    ((24 : ℤ) • occupation_second_X) 3 1 j =
    ((terms_occupation_second_X.map (fun t => t.1 • basis t.2)).sum) 3 1 j := by
  rw [direct_terms_occupation_second_X]
  decide +kernel

theorem identity_occupation_second_X_row_50 : ∀ j : Fin 16,
    ((24 : ℤ) • occupation_second_X) 3 2 j =
    ((terms_occupation_second_X.map (fun t => t.1 • basis t.2)).sum) 3 2 j := by
  rw [direct_terms_occupation_second_X]
  decide +kernel

theorem identity_occupation_second_X_row_51 : ∀ j : Fin 16,
    ((24 : ℤ) • occupation_second_X) 3 3 j =
    ((terms_occupation_second_X.map (fun t => t.1 • basis t.2)).sum) 3 3 j := by
  rw [direct_terms_occupation_second_X]
  decide +kernel


end RecognitionPhysics.Derivation.Foundation.NativeRetainedPauliCertificate
