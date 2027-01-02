import RecognitionPhysics.Derivation.Foundation.Pauli.Identity05EntryChunked

namespace RecognitionPhysics.Derivation.Foundation.NativeRetainedPauliCertificate
open Matrix
open scoped BigOperators
theorem identity_residue_first_Z_entry_00_00 :
    ((192 : ℤ) • residue_first_Z) 0 0 0 =
    ((terms_residue_first_Z.map (fun t => t.1 • basis t.2)).sum) 0 0 0 :=
  identity_residue_first_Z_entry_chunked
end RecognitionPhysics.Derivation.Foundation.NativeRetainedPauliCertificate
