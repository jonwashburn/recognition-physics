import RecognitionPhysics.Derivation.Foundation.NativePhotonCreation
import RecognitionPhysics.Derivation.Foundation.NativePhotonOrthogonalSymmetrization

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonAnnihilationPairing

open NativePhotonPhysicalField NativePhotonFreeField NativePhotonCreation
open NativePhotonTensorInsertion NativePhotonOrthogonalSymmetrization
open scoped InnerProductSpace

noncomputable section

theorem createSector_inner (n : ℕ) (g : Sector 1) (f : Sector n)
    (v : Sector (n + 1)) :
    inner ℂ (createSector n g f) v =
      (Real.sqrt (n + 1) : ℂ) * inner ℂ (insert n g f) (v : RawSector (n + 1)) := by
  change inner ℂ ((Real.sqrt (n + 1) : ℂ) •
      NativePhotonSymmetrization.symmetrizer (n + 1) (insert n g f))
    (v : RawSector (n + 1)) = _
  rw [inner_smul_left,
    inner_symmetrizer_of_symmetric (n + 1) (insert n g f) v v.property.1]
  simp

theorem annihilateSector_inner (n : ℕ) (g : Sector 1) (f : Sector n)
    (v : Sector (n + 1)) :
    inner ℂ f (annihilateSector n g v) =
      (Real.sqrt (n + 1) : ℂ) * inner ℂ (insert n g f) (v : RawSector (n + 1)) := by
  rw [← annihilateSector_adjoint]
  exact createSector_inner n g f v

end
end RecognitionPhysics.Derivation.Foundation.NativePhotonAnnihilationPairing
