import RecognitionPhysics.Derivation.Foundation.Pauli.DirectTerms

namespace RecognitionPhysics.Derivation.Foundation.NativeRetainedPauliCertificate
open Matrix
open scoped BigOperators
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem identity_occupation_second_X_row_52 : ∀ j : Fin 16,
    ((24 : ℤ) • occupation_second_X) 3 4 j =
    ((terms_occupation_second_X.map (fun t => t.1 • basis t.2)).sum) 3 4 j := by
  rw [direct_terms_occupation_second_X]
  decide +kernel

theorem identity_occupation_second_X_row_53 : ∀ j : Fin 16,
    ((24 : ℤ) • occupation_second_X) 3 5 j =
    ((terms_occupation_second_X.map (fun t => t.1 • basis t.2)).sum) 3 5 j := by
  rw [direct_terms_occupation_second_X]
  decide +kernel

theorem identity_occupation_second_X_row_54 : ∀ j : Fin 16,
    ((24 : ℤ) • occupation_second_X) 3 6 j =
    ((terms_occupation_second_X.map (fun t => t.1 • basis t.2)).sum) 3 6 j := by
  rw [direct_terms_occupation_second_X]
  decide +kernel

theorem identity_occupation_second_X_row_55 : ∀ j : Fin 16,
    ((24 : ℤ) • occupation_second_X) 3 7 j =
    ((terms_occupation_second_X.map (fun t => t.1 • basis t.2)).sum) 3 7 j := by
  rw [direct_terms_occupation_second_X]
  decide +kernel


end RecognitionPhysics.Derivation.Foundation.NativeRetainedPauliCertificate
