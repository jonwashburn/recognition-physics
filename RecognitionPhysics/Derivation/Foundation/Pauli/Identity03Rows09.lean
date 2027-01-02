import RecognitionPhysics.Derivation.Foundation.Pauli.DirectTerms

namespace RecognitionPhysics.Derivation.Foundation.NativeRetainedPauliCertificate
open Matrix
open scoped BigOperators
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem identity_occupation_second_Z_row_36 : ∀ j : Fin 16,
    ((12 : ℤ) • occupation_second_Z) 2 4 j =
    ((terms_occupation_second_Z.map (fun t => t.1 • basis t.2)).sum) 2 4 j := by
  rw [direct_terms_occupation_second_Z]
  decide +kernel

theorem identity_occupation_second_Z_row_37 : ∀ j : Fin 16,
    ((12 : ℤ) • occupation_second_Z) 2 5 j =
    ((terms_occupation_second_Z.map (fun t => t.1 • basis t.2)).sum) 2 5 j := by
  rw [direct_terms_occupation_second_Z]
  decide +kernel

theorem identity_occupation_second_Z_row_38 : ∀ j : Fin 16,
    ((12 : ℤ) • occupation_second_Z) 2 6 j =
    ((terms_occupation_second_Z.map (fun t => t.1 • basis t.2)).sum) 2 6 j := by
  rw [direct_terms_occupation_second_Z]
  decide +kernel

theorem identity_occupation_second_Z_row_39 : ∀ j : Fin 16,
    ((12 : ℤ) • occupation_second_Z) 2 7 j =
    ((terms_occupation_second_Z.map (fun t => t.1 • basis t.2)).sum) 2 7 j := by
  rw [direct_terms_occupation_second_Z]
  decide +kernel


end RecognitionPhysics.Derivation.Foundation.NativeRetainedPauliCertificate
