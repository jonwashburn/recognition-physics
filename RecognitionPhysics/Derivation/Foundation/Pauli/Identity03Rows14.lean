import RecognitionPhysics.Derivation.Foundation.Pauli.DirectTerms

namespace RecognitionPhysics.Derivation.Foundation.NativeRetainedPauliCertificate
open Matrix
open scoped BigOperators
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem identity_occupation_second_Z_row_56 : ∀ j : Fin 16,
    ((12 : ℤ) • occupation_second_Z) 3 8 j =
    ((terms_occupation_second_Z.map (fun t => t.1 • basis t.2)).sum) 3 8 j := by
  rw [direct_terms_occupation_second_Z]
  decide +kernel

theorem identity_occupation_second_Z_row_57 : ∀ j : Fin 16,
    ((12 : ℤ) • occupation_second_Z) 3 9 j =
    ((terms_occupation_second_Z.map (fun t => t.1 • basis t.2)).sum) 3 9 j := by
  rw [direct_terms_occupation_second_Z]
  decide +kernel

theorem identity_occupation_second_Z_row_58 : ∀ j : Fin 16,
    ((12 : ℤ) • occupation_second_Z) 3 10 j =
    ((terms_occupation_second_Z.map (fun t => t.1 • basis t.2)).sum) 3 10 j := by
  rw [direct_terms_occupation_second_Z]
  decide +kernel

theorem identity_occupation_second_Z_row_59 : ∀ j : Fin 16,
    ((12 : ℤ) • occupation_second_Z) 3 11 j =
    ((terms_occupation_second_Z.map (fun t => t.1 • basis t.2)).sum) 3 11 j := by
  rw [direct_terms_occupation_second_Z]
  decide +kernel


end RecognitionPhysics.Derivation.Foundation.NativeRetainedPauliCertificate
