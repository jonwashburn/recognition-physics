import RecognitionPhysics.Derivation.Foundation.Pauli.DirectTerms

namespace RecognitionPhysics.Derivation.Foundation.NativeRetainedPauliCertificate
open Matrix
open scoped BigOperators
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem identity_occupation_second_X_row_32 : ∀ j : Fin 16,
    ((24 : ℤ) • occupation_second_X) 2 0 j =
    ((terms_occupation_second_X.map (fun t => t.1 • basis t.2)).sum) 2 0 j := by
  rw [direct_terms_occupation_second_X]
  decide +kernel

theorem identity_occupation_second_X_row_33 : ∀ j : Fin 16,
    ((24 : ℤ) • occupation_second_X) 2 1 j =
    ((terms_occupation_second_X.map (fun t => t.1 • basis t.2)).sum) 2 1 j := by
  rw [direct_terms_occupation_second_X]
  decide +kernel

theorem identity_occupation_second_X_row_34 : ∀ j : Fin 16,
    ((24 : ℤ) • occupation_second_X) 2 2 j =
    ((terms_occupation_second_X.map (fun t => t.1 • basis t.2)).sum) 2 2 j := by
  rw [direct_terms_occupation_second_X]
  decide +kernel

theorem identity_occupation_second_X_row_35 : ∀ j : Fin 16,
    ((24 : ℤ) • occupation_second_X) 2 3 j =
    ((terms_occupation_second_X.map (fun t => t.1 • basis t.2)).sum) 2 3 j := by
  rw [direct_terms_occupation_second_X]
  decide +kernel


end RecognitionPhysics.Derivation.Foundation.NativeRetainedPauliCertificate
