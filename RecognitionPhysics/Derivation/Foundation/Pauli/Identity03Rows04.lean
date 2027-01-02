import RecognitionPhysics.Derivation.Foundation.Pauli.DirectTerms

namespace RecognitionPhysics.Derivation.Foundation.NativeRetainedPauliCertificate
open Matrix
open scoped BigOperators
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem identity_occupation_second_Z_row_16 : ∀ j : Fin 16,
    ((12 : ℤ) • occupation_second_Z) 1 0 j =
    ((terms_occupation_second_Z.map (fun t => t.1 • basis t.2)).sum) 1 0 j := by
  rw [direct_terms_occupation_second_Z]
  decide +kernel

theorem identity_occupation_second_Z_row_17 : ∀ j : Fin 16,
    ((12 : ℤ) • occupation_second_Z) 1 1 j =
    ((terms_occupation_second_Z.map (fun t => t.1 • basis t.2)).sum) 1 1 j := by
  rw [direct_terms_occupation_second_Z]
  decide +kernel

theorem identity_occupation_second_Z_row_18 : ∀ j : Fin 16,
    ((12 : ℤ) • occupation_second_Z) 1 2 j =
    ((terms_occupation_second_Z.map (fun t => t.1 • basis t.2)).sum) 1 2 j := by
  rw [direct_terms_occupation_second_Z]
  decide +kernel

theorem identity_occupation_second_Z_row_19 : ∀ j : Fin 16,
    ((12 : ℤ) • occupation_second_Z) 1 3 j =
    ((terms_occupation_second_Z.map (fun t => t.1 • basis t.2)).sum) 1 3 j := by
  rw [direct_terms_occupation_second_Z]
  decide +kernel


end RecognitionPhysics.Derivation.Foundation.NativeRetainedPauliCertificate
