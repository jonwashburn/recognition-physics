import RecognitionPhysics.Derivation.Foundation.NativePhotonCreationCommutation
import RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativePhotonExponentialGram
import RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativePhotonExponentialTotality

noncomputable section

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonCoherentEnergyKernel

open NativePhotonPhysicalField NativePhotonCreation NativePhotonFockOperators
open NativePhotonExponentialVector NativePhotonExponentialEigenvector
open NativePhotonCreationCommutation
open RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativePhotonExponentialGram
open RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativePhotonExponentialTotality
open RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativePhotonFiniteWeyl
open scoped InnerProductSpace

local instance (n : ℕ) : NormedSpace ℂ (Sector n) := inferInstance
local instance : NormedSpace ℂ Carrier := inferInstance

theorem exponentialVector_freeEnergy_inner {CE : ℝ} (hCE : 0 ≤ CE)
    (f g : Sector 1) :
    inner ℂ (exponentialVector f)
      (freeEnergy hCE
        ⟨exponentialVector g, exponentialVector_mem_freeEnergy hCE g⟩) =
      inner ℂ f (energy hCE 1 g) *
        inner ℂ (exponentialVector f) (exponentialVector g) := by
  rw [freeEnergy_exponentialVector]
  have hp := NativePhotonFockShift.raising_isFormalAdjoint_lowering
    (fun n => createSector n (energy hCE 1 g))
    ⟨exponentialVector g,
      exponentialVector_mem_creation g (energy hCE 1 g)⟩
    ⟨exponentialVector f,
      exponentialVector_mem_annihilation f (energy hCE 1 g)⟩
  change inner ℂ
      (creation (energy hCE 1 g)
        ⟨exponentialVector g,
          exponentialVector_mem_creation g (energy hCE 1 g)⟩)
      (exponentialVector f) =
    inner ℂ (exponentialVector g)
      (annihilation (energy hCE 1 g)
        ⟨exponentialVector f,
          exponentialVector_mem_annihilation f (energy hCE 1 g)⟩) at hp
  rw [annihilation_exponentialVector, inner_smul_right] at hp
  simpa only [map_mul, inner_conj_symm] using
    congrArg (starRingEnd ℂ) hp

theorem exponentialVector_freeEnergy_inner_exp {CE : ℝ} (hCE : 0 ≤ CE)
    (f g : Sector 1) :
    inner ℂ (exponentialVector f)
      (freeEnergy hCE
        ⟨exponentialVector g, exponentialVector_mem_freeEnergy hCE g⟩) =
      inner ℂ f (energy hCE 1 g) * Complex.exp (inner ℂ f g) := by
  rw [exponentialVector_freeEnergy_inner, exponentialVector_inner]

theorem fullWeyl_exponentialVector_mem_freeEnergy {CE : ℝ} (hCE : 0 ≤ CE)
    (z g : Sector 1) :
    fullWeyl z (exponentialVector g) ∈ (freeEnergy hCE).domain := by
  rw [fullWeyl_generator]
  exact (freeEnergy hCE).domain.smul_mem (amplitude z g)
    (exponentialVector_mem_freeEnergy hCE (g + z))

theorem fullWeyl_exponentialVector_freeEnergy_inner {CE : ℝ} (hCE : 0 ≤ CE)
    (z f g : Sector 1) :
    inner ℂ (fullWeyl z (exponentialVector f))
      (freeEnergy hCE
        ⟨fullWeyl z (exponentialVector g),
          fullWeyl_exponentialVector_mem_freeEnergy hCE z g⟩) =
      inner ℂ (f + z) (energy hCE 1 (g + z)) *
        inner ℂ (exponentialVector f) (exponentialVector g) := by
  have hv :
      (⟨fullWeyl z (exponentialVector g),
        fullWeyl_exponentialVector_mem_freeEnergy hCE z g⟩ :
          (freeEnergy hCE).domain) =
      amplitude z g •
        (⟨exponentialVector (g + z),
          exponentialVector_mem_freeEnergy hCE (g + z)⟩ :
            (freeEnergy hCE).domain) := by
    apply Subtype.ext
    exact fullWeyl_generator z g
  have hB := congrArg (freeEnergy hCE).toFun hv
  rw [map_smul] at hB
  change freeEnergy hCE
      ⟨fullWeyl z (exponentialVector g),
        fullWeyl_exponentialVector_mem_freeEnergy hCE z g⟩ =
      amplitude z g • freeEnergy hCE
        ⟨exponentialVector (g + z), exponentialVector_mem_freeEnergy hCE (g + z)⟩ at hB
  have hgram := (fullWeyl z).inner_map_map
    (exponentialVector f) (exponentialVector g)
  simp only [fullWeyl_generator, inner_smul_left, inner_smul_right] at hgram
  rw [hB, fullWeyl_generator, inner_smul_left, inner_smul_right,
    exponentialVector_freeEnergy_inner]
  calc
    _ = inner ℂ (f + z) (energy hCE 1 (g + z)) *
        (amplitude z g * ((starRingEnd ℂ) (amplitude z f) *
          inner ℂ (exponentialVector (f + z)) (exponentialVector (g + z)))) := by
      ring
    _ = _ := by rw [hgram]

end RecognitionPhysics.Derivation.Foundation.NativePhotonCoherentEnergyKernel

end
