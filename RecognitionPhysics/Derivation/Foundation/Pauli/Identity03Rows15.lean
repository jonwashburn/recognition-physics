import RecognitionPhysics.Derivation.Foundation.Pauli.DirectTerms

namespace RecognitionPhysics.Derivation.Foundation.NativeRetainedPauliCertificate
open Matrix
open scoped BigOperators
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem identity_occupation_second_Z_row_60 : ∀ j : Fin 16,
    ((12 : ℤ) • occupation_second_Z) 3 12 j =
    ((terms_occupation_second_Z.map (fun t => t.1 • basis t.2)).sum) 3 12 j := by
  rw [direct_terms_occupation_second_Z]
  decide +kernel

theorem identity_occupation_second_Z_row_61 : ∀ j : Fin 16,
    ((12 : ℤ) • occupation_second_Z) 3 13 j =
    ((terms_occupation_second_Z.map (fun t => t.1 • basis t.2)).sum) 3 13 j := by
  rw [direct_terms_occupation_second_Z]
  decide +kernel

theorem identity_occupation_second_Z_row_62 : ∀ j : Fin 16,
    ((12 : ℤ) • occupation_second_Z) 3 14 j =
    ((terms_occupation_second_Z.map (fun t => t.1 • basis t.2)).sum) 3 14 j := by
  rw [direct_terms_occupation_second_Z]
  decide +kernel

theorem identity_occupation_second_Z_row_63 : ∀ j : Fin 16,
    ((12 : ℤ) • occupation_second_Z) 3 15 j =
    ((terms_occupation_second_Z.map (fun t => t.1 • basis t.2)).sum) 3 15 j := by
  rw [direct_terms_occupation_second_Z]
  decide +kernel


end RecognitionPhysics.Derivation.Foundation.NativeRetainedPauliCertificate
