import RecognitionPhysics.Derivation.Foundation.NativePhotonCoherentGround

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonCoherentExpectation

open NativePhotonPhysicalField NativePhotonCreation
open NativePhotonWeightedInsertion NativePhotonFockOperators
open NativePhotonFieldRelativeBound NativePhotonSourceHamiltonian
open NativePhotonExponentialVector NativePhotonExponentialEigenvector
open NativePhotonCreationCommutation NativePhotonCoherentGround
open scoped InnerProductSpace
noncomputable section

local instance (n : ℕ) : NormedSpace ℂ (Sector n) := inferInstance
local instance : NormedSpace ℂ Carrier := inferInstance

def coherentScale (g : Sector 1) : ℂ := ((‖exponentialVector g‖⁻¹ : ℝ) : ℂ)

def coherentVector (g : Sector 1) : Carrier := coherentScale g • exponentialVector g

theorem coherentVector_norm (g : Sector 1) : ‖coherentVector g‖ = 1 := by
  have hn : ‖exponentialVector g‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (exponentialVector_ne_zero g)
  rw [coherentVector, norm_smul, coherentScale,
    Complex.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg (exponentialVector g))),
    inv_mul_cancel₀ hn]

theorem coherentVector_inner_self (g : Sector 1) :
    inner ℂ (coherentVector g) (coherentVector g) = 1 := by
  rw [inner_self_eq_norm_sq_to_K, coherentVector_norm]
  norm_num

theorem coherentVector_mem_freeEnergy {CE : ℝ} (hCE : 0 ≤ CE) (g : Sector 1) :
    coherentVector g ∈ (freeEnergy hCE).domain :=
  (freeEnergy hCE).domain.smul_mem (coherentScale g)
    (exponentialVector_mem_freeEnergy hCE g)

theorem coherentVector_mem_creation (g h : Sector 1) :
    coherentVector g ∈ (creation h).domain :=
  (creation h).domain.smul_mem (coherentScale g) (exponentialVector_mem_creation g h)

theorem coherentVector_mem_annihilation (g h : Sector 1) :
    coherentVector g ∈ (annihilation h).domain :=
  (annihilation h).domain.smul_mem (coherentScale g) (exponentialVector_mem_annihilation g h)

theorem coherentVector_mem_sourceField {CE : ℝ} (hCE : 0 ≤ CE) (z g : Sector 1) :
    coherentVector g ∈ (sourceField hCE z).domain := coherentVector_mem_freeEnergy hCE g

theorem coherentVector_mem_hamiltonian {CE : ℝ} (hCE : 0 ≤ CE)
    (z g : Sector 1) (q : ℝ) : coherentVector g ∈ (hamiltonian hCE z q).domain :=
  coherentVector_mem_freeEnergy hCE g

theorem annihilation_coherentVector (g h : Sector 1) :
    annihilation h ⟨coherentVector g, coherentVector_mem_annihilation g h⟩ =
      inner ℂ h g • coherentVector g := by
  change (annihilation h).toFun (coherentScale g •
      (⟨exponentialVector g, exponentialVector_mem_annihilation g h⟩ :
        (annihilation h).domain)) = inner ℂ h g • (coherentScale g • exponentialVector g)
  rw [map_smul]
  change coherentScale g • annihilation h
      ⟨exponentialVector g, exponentialVector_mem_annihilation g h⟩ =
    inner ℂ h g • (coherentScale g • exponentialVector g)
  rw [annihilation_exponentialVector]
  exact smul_comm _ _ _

theorem coherent_annihilation_inner (g h : Sector 1) :
    inner ℂ (coherentVector g)
      (annihilation h ⟨coherentVector g, coherentVector_mem_annihilation g h⟩) =
      inner ℂ h g := by
  rw [annihilation_coherentVector, inner_smul_right, coherentVector_inner_self, mul_one]

theorem coherent_creation_inner (g h : Sector 1) :
    inner ℂ (coherentVector g)
      (creation h ⟨coherentVector g, coherentVector_mem_creation g h⟩) = inner ℂ g h := by
  have hp := NativePhotonFockShift.raising_isFormalAdjoint_lowering
    (fun n => createSector n h)
    ⟨coherentVector g, coherentVector_mem_creation g h⟩
    ⟨coherentVector g, coherentVector_mem_annihilation g h⟩
  change inner ℂ (creation h ⟨coherentVector g, coherentVector_mem_creation g h⟩)
      (coherentVector g) = inner ℂ (coherentVector g)
      (annihilation h ⟨coherentVector g, coherentVector_mem_annihilation g h⟩) at hp
  rw [coherent_annihilation_inner] at hp
  simpa only [inner_conj_symm] using congrArg (starRingEnd ℂ) hp

theorem freeEnergy_coherentVector {CE : ℝ} (hCE : 0 ≤ CE) (g : Sector 1) :
    freeEnergy hCE ⟨coherentVector g, coherentVector_mem_freeEnergy hCE g⟩ =
      creation (energy hCE 1 g)
        ⟨coherentVector g, coherentVector_mem_creation g (energy hCE 1 g)⟩ := by
  change (freeEnergy hCE).toFun (coherentScale g •
      (⟨exponentialVector g, exponentialVector_mem_freeEnergy hCE g⟩ :
        (freeEnergy hCE).domain)) =
    (creation (energy hCE 1 g)).toFun (coherentScale g •
      (⟨exponentialVector g, exponentialVector_mem_creation g (energy hCE 1 g)⟩ :
        (creation (energy hCE 1 g)).domain))
  rw [map_smul, map_smul]
  exact congrArg (fun ψ : Carrier => coherentScale g • ψ) (freeEnergy_exponentialVector hCE g)

theorem coherent_freeEnergy_inner_general {CE : ℝ} (hCE : 0 ≤ CE) (g : Sector 1) :
    inner ℂ (coherentVector g)
      (freeEnergy hCE ⟨coherentVector g, coherentVector_mem_freeEnergy hCE g⟩) =
      inner ℂ g (energy hCE 1 g) := by
  rw [freeEnergy_coherentVector, coherent_creation_inner]

theorem coherent_sourceField_inner_general {CE : ℝ} (hCE : 0 ≤ CE) (z g : Sector 1) :
    inner ℂ (coherentVector g)
      (sourceField hCE z ⟨coherentVector g, coherentVector_mem_freeEnergy hCE g⟩) =
      inner ℂ g (energy hCE 1 z) + inner ℂ (energy hCE 1 z) g := by
  change inner ℂ (coherentVector g)
    (creation (energy hCE 1 z)
        ⟨coherentVector g, coherentVector_mem_creation g (energy hCE 1 z)⟩ +
      annihilation (energy hCE 1 z)
        ⟨coherentVector g, coherentVector_mem_annihilation g (energy hCE 1 z)⟩) = _
  rw [inner_add_right, coherent_creation_inner, coherent_annihilation_inner]

theorem inner_energy_self {CE : ℝ} (hCE : 0 ≤ CE) (z : Sector 1) :
    inner ℂ z (energy hCE 1 z) = (‖sqrtOnePhoton hCE z‖ ^ 2 : ℝ) := by
  simpa only [inner_conj_symm, Complex.conj_ofReal] using
    congrArg (starRingEnd ℂ) (energy_inner_self hCE z)

theorem coherent_freeEnergy_inner {CE : ℝ} (hCE : 0 ≤ CE) (z : Sector 1) (t : ℝ) :
    inner ℂ (coherentVector ((t : ℂ) • z))
      (freeEnergy hCE ⟨coherentVector ((t : ℂ) • z),
        coherentVector_mem_freeEnergy hCE ((t : ℂ) • z)⟩) =
      (t ^ 2 * ‖sqrtOnePhoton hCE z‖ ^ 2 : ℝ) := by
  rw [coherent_freeEnergy_inner_general, map_smul, inner_smul_left,
    inner_smul_right, Complex.conj_ofReal, inner_energy_self]
  push_cast
  ring

theorem coherent_freeEnergy_expectation {CE : ℝ} (hCE : 0 ≤ CE)
    (z : Sector 1) (t : ℝ) :
    (inner ℂ (coherentVector ((t : ℂ) • z))
      (freeEnergy hCE ⟨coherentVector ((t : ℂ) • z),
        coherentVector_mem_freeEnergy hCE ((t : ℂ) • z)⟩)).re =
      t ^ 2 * ‖sqrtOnePhoton hCE z‖ ^ 2 := by
  simpa only [Complex.ofReal_re] using congrArg Complex.re (coherent_freeEnergy_inner hCE z t)

theorem coherent_sourceField_inner {CE : ℝ} (hCE : 0 ≤ CE) (z : Sector 1) (t : ℝ) :
    inner ℂ (coherentVector ((t : ℂ) • z))
      (sourceField hCE z ⟨coherentVector ((t : ℂ) • z),
        coherentVector_mem_freeEnergy hCE ((t : ℂ) • z)⟩) =
      (2 * t * ‖sqrtOnePhoton hCE z‖ ^ 2 : ℝ) := by
  rw [coherent_sourceField_inner_general, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, inner_energy_self, energy_inner_self]
  push_cast
  ring

theorem coherent_sourceField_expectation {CE : ℝ} (hCE : 0 ≤ CE)
    (z : Sector 1) (t : ℝ) :
    (inner ℂ (coherentVector ((t : ℂ) • z))
      (sourceField hCE z ⟨coherentVector ((t : ℂ) • z),
        coherentVector_mem_freeEnergy hCE ((t : ℂ) • z)⟩)).re =
      2 * t * ‖sqrtOnePhoton hCE z‖ ^ 2 := by
  simpa only [Complex.ofReal_re] using congrArg Complex.re (coherent_sourceField_inner hCE z t)

theorem coherent_hamiltonian_inner {CE : ℝ} (hCE : 0 ≤ CE)
    (z : Sector 1) (t q : ℝ) :
    inner ℂ (coherentVector ((t : ℂ) • z))
      (hamiltonian hCE z q ⟨coherentVector ((t : ℂ) • z),
        coherentVector_mem_freeEnergy hCE ((t : ℂ) • z)⟩) =
      ((t + q) ^ 2 * ‖sqrtOnePhoton hCE z‖ ^ 2 : ℝ) := by
  have hf := coherent_sourceField_inner hCE z t
  change inner ℂ (coherentVector ((t : ℂ) • z))
      (sourceFieldOnFree hCE z ⟨coherentVector ((t : ℂ) • z),
        coherentVector_mem_freeEnergy hCE ((t : ℂ) • z)⟩) =
    (2 * t * ‖sqrtOnePhoton hCE z‖ ^ 2 : ℝ) at hf
  rw [hamiltonian_apply, inner_add_right, inner_add_right, inner_smul_right,
    inner_smul_right, coherent_freeEnergy_inner, hf, coherentVector_inner_self]
  simp only [compensation, mul_one]
  push_cast
  ring

theorem coherent_hamiltonian_expectation {CE : ℝ} (hCE : 0 ≤ CE)
    (z : Sector 1) (t q : ℝ) :
    (inner ℂ (coherentVector ((t : ℂ) • z))
      (hamiltonian hCE z q ⟨coherentVector ((t : ℂ) • z),
        coherentVector_mem_freeEnergy hCE ((t : ℂ) • z)⟩)).re =
      (t + q) ^ 2 * ‖sqrtOnePhoton hCE z‖ ^ 2 := by
  simpa only [Complex.ofReal_re] using congrArg Complex.re (coherent_hamiltonian_inner hCE z t q)

end
end RecognitionPhysics.Derivation.Foundation.NativePhotonCoherentExpectation
