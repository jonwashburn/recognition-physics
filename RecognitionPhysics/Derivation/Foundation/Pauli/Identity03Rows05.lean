import RecognitionPhysics.Derivation.Foundation.Pauli.DirectTerms

namespace RecognitionPhysics.Derivation.Foundation.NativeRetainedPauliCertificate
open Matrix
open scoped BigOperators
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem identity_occupation_second_Z_row_20 : ∀ j : Fin 16,
    ((12 : ℤ) • occupation_second_Z) 1 4 j =
    ((terms_occupation_second_Z.map (fun t => t.1 • basis t.2)).sum) 1 4 j := by
  rw [direct_terms_occupation_second_Z]
  decide +kernel

theorem identity_occupation_second_Z_row_21 : ∀ j : Fin 16,
    ((12 : ℤ) • occupation_second_Z) 1 5 j =
    ((terms_occupation_second_Z.map (fun t => t.1 • basis t.2)).sum) 1 5 j := by
  rw [direct_terms_occupation_second_Z]
  decide +kernel

theorem identity_occupation_second_Z_row_22 : ∀ j : Fin 16,
    ((12 : ℤ) • occupation_second_Z) 1 6 j =
    ((terms_occupation_second_Z.map (fun t => t.1 • basis t.2)).sum) 1 6 j := by
  rw [direct_terms_occupation_second_Z]
  decide +kernel

theorem identity_occupation_second_Z_row_23 : ∀ j : Fin 16,
    ((12 : ℤ) • occupation_second_Z) 1 7 j =
    ((terms_occupation_second_Z.map (fun t => t.1 • basis t.2)).sum) 1 7 j := by
  rw [direct_terms_occupation_second_Z]
  decide +kernel


end RecognitionPhysics.Derivation.Foundation.NativeRetainedPauliCertificate
