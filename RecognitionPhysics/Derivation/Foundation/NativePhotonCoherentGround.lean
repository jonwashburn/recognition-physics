import RecognitionPhysics.Derivation.Foundation.NativePhotonSourceHamiltonian
import RecognitionPhysics.Derivation.Foundation.NativePhotonExponentialEigenvector
import RecognitionPhysics.Derivation.Foundation.NativePhotonCreationCommutation

/-!
# Coherent vectors for a prescribed source

The source, the hypotheses on its modes and the Hamiltonian in the
statement specify the model to which the ground state belongs.
-/

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonCoherentGround

open NativePhotonPhysicalField NativePhotonFreeField NativePhotonCreation
open NativePhotonWeightedInsertion NativePhotonCoordinateEnergy
open NativePhotonFockOperators NativePhotonFieldRelativeBound
open NativePhotonExponentialVector NativePhotonExponentialEigenvector
open NativePhotonCanonicalRelation NativePhotonCreationCommutation
open NativePhotonSourceHamiltonian
open scoped InnerProductSpace
noncomputable section

local instance (n : ℕ) : NormedSpace ℂ (Sector n) := inferInstance
local instance : NormedSpace ℂ Carrier := inferInstance

theorem energy_inner_self {CE : ℝ} (hCE : 0 ≤ CE) (z : Sector 1) :
    inner ℂ (energy hCE 1 z) z = (‖sqrtOnePhoton hCE z‖ ^ 2 : ℝ) := by
  have hs := (sqrtCoordinateEnergy_isSelfAdjoint hCE 1 0).isSymmetric
    (sqrtCoordinateEnergy hCE 1 0 (z : RawSector 1)) (z : RawSector 1)
  change inner ℂ (sqrtOnePhoton hCE (sqrtOnePhoton hCE z)) z =
    inner ℂ (sqrtOnePhoton hCE z) (sqrtOnePhoton hCE z) at hs
  rw [sqrtOnePhoton_square, inner_self_eq_norm_sq_to_K] at hs
  simpa only [RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow] using hs

theorem creation_smul_exponentialVector (g h : Sector 1) (a : ℂ) :
    creation (a • h)
      ⟨exponentialVector g, exponentialVector_mem_creation g (a • h)⟩ =
    a • creation h ⟨exponentialVector g, exponentialVector_mem_creation g h⟩ := by
  apply lp.ext
  funext n
  cases n with
  | zero => simp only [creation_apply_zero, lp.coeFn_smul, Pi.smul_apply, smul_zero]
  | succ n =>
      change createSector n (a • h) (exponentialVector g n) =
        a • createSector n h (exponentialVector g n)
      rw [createSector_smul_source, ContinuousLinearMap.smul_apply]

theorem freeEnergy_exponential_scaled_source {CE : ℝ} (hCE : 0 ≤ CE)
    (z : Sector 1) (a : ℂ) :
    freeEnergy hCE
      ⟨exponentialVector (a • z), exponentialVector_mem_freeEnergy hCE (a • z)⟩ =
    a • sourceCreationOnFree hCE z
      ⟨exponentialVector (a • z), exponentialVector_mem_freeEnergy hCE (a • z)⟩ := by
  apply lp.ext
  funext n
  cases n with
  | zero =>
      change energy hCE 0 (exponentialSector (a • z) 0) = a • (0 : Sector 0)
      rw [NativePhotonPhysicalVacuum.energy_zero, smul_zero]
  | succ n =>
      change energy hCE (n + 1) (exponentialSector (a • z) (n + 1)) =
        a • createSector n (energy hCE 1 z) (exponentialSector (a • z) n)
      rw [energy_exponentialSector_succ, map_smul,
        createSector_smul_source, ContinuousLinearMap.smul_apply]

theorem sourceAnnihilation_exponential_scaled_source {CE : ℝ} (hCE : 0 ≤ CE)
    (z : Sector 1) (a : ℂ) :
    sourceAnnihilationOnFree hCE z
      ⟨exponentialVector (a • z), exponentialVector_mem_freeEnergy hCE (a • z)⟩ =
      (a * (‖sqrtOnePhoton hCE z‖ ^ 2 : ℝ)) • exponentialVector (a • z) := by
  apply lp.ext
  funext n
  change annihilateSector n (energy hCE 1 z) (exponentialSector (a • z) (n + 1)) =
    (a * (‖sqrtOnePhoton hCE z‖ ^ 2 : ℝ)) • exponentialSector (a • z) n
  rw [annihilateSector_exponentialSector, inner_smul_right, energy_inner_self]

theorem hamiltonian_exponential_zero {CE : ℝ} (hCE : 0 ≤ CE)
    (z : Sector 1) (q : ℝ) :
    hamiltonian hCE z q
      ⟨exponentialVector (-(q : ℂ) • z),
        exponentialVector_mem_freeEnergy hCE (-(q : ℂ) • z)⟩ = 0 := by
  rw [hamiltonian_apply]
  change freeEnergy hCE
      ⟨exponentialVector (-(q : ℂ) • z), exponentialVector_mem_freeEnergy hCE _⟩ +
    (q : ℂ) • (sourceCreationOnFree hCE z
      ⟨exponentialVector (-(q : ℂ) • z), exponentialVector_mem_freeEnergy hCE _⟩ +
      sourceAnnihilationOnFree hCE z
      ⟨exponentialVector (-(q : ℂ) • z), exponentialVector_mem_freeEnergy hCE _⟩) +
    (compensation hCE z q : ℂ) • exponentialVector (-(q : ℂ) • z) = 0
  rw [freeEnergy_exponential_scaled_source, sourceAnnihilation_exponential_scaled_source]
  have hc : (q : ℂ) * (-(q : ℂ) * (‖sqrtOnePhoton hCE z‖ ^ 2 : ℝ)) +
      (compensation hCE z q : ℂ) = 0 := by
    simp only [compensation, Complex.ofReal_mul, Complex.ofReal_pow]
    ring
  calc
    -(q : ℂ) • sourceCreationOnFree hCE z
        ⟨exponentialVector (-(q : ℂ) • z), exponentialVector_mem_freeEnergy hCE _⟩ +
      (q : ℂ) • (sourceCreationOnFree hCE z
        ⟨exponentialVector (-(q : ℂ) • z), exponentialVector_mem_freeEnergy hCE _⟩ +
        (-(q : ℂ) * (‖sqrtOnePhoton hCE z‖ ^ 2 : ℝ)) •
          exponentialVector (-(q : ℂ) • z)) +
      (compensation hCE z q : ℂ) • exponentialVector (-(q : ℂ) • z) =
      ((q : ℂ) * (-(q : ℂ) * (‖sqrtOnePhoton hCE z‖ ^ 2 : ℝ)) +
        (compensation hCE z q : ℂ)) • exponentialVector (-(q : ℂ) • z) := by
          rw [smul_add, smul_smul, ← add_assoc, ← add_smul,
            neg_add_cancel, zero_smul, zero_add, ← add_smul]
    _ = 0 := by rw [hc, zero_smul]

theorem exists_normalized_zero {CE : ℝ} (hCE : 0 ≤ CE) (z : Sector 1) (q : ℝ) :
    ∃ ψ : (hamiltonian hCE z q).domain,
      ‖(ψ : Carrier)‖ = 1 ∧ hamiltonian hCE z q ψ = 0 := by
  let e : Carrier := exponentialVector (-(q : ℂ) • z)
  let v : (hamiltonian hCE z q).domain :=
    ⟨e, exponentialVector_mem_freeEnergy hCE (-(q : ℂ) • z)⟩
  have hn : ‖e‖ ≠ 0 := norm_ne_zero_iff.mpr (exponentialVector_ne_zero _)
  refine ⟨((‖e‖⁻¹ : ℝ) : ℂ) • v, ?_, ?_⟩
  · change ‖((‖e‖⁻¹ : ℝ) : ℂ) • e‖ = 1
    rw [norm_smul, Complex.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg e)),
      inv_mul_cancel₀ hn]
  · change (hamiltonian hCE z q).toFun (((‖e‖⁻¹ : ℝ) : ℂ) • v) = 0
    rw [map_smul]
    have hv : hamiltonian hCE z q v = 0 := hamiltonian_exponential_zero hCE z q
    change ((‖e‖⁻¹ : ℝ) : ℂ) • hamiltonian hCE z q v = 0
    rw [hv, smul_zero]

theorem exists_normalized_ground {CE : ℝ} (hCE : 0 ≤ CE) (z : Sector 1) (q : ℝ) :
    ∃ ψ : (hamiltonian hCE z q).domain,
      ‖(ψ : Carrier)‖ = 1 ∧ hamiltonian hCE z q ψ = 0 ∧
      ∀ φ : (hamiltonian hCE z q).domain,
        0 ≤ (inner ℂ (φ : Carrier) (hamiltonian hCE z q φ)).re := by
  obtain ⟨ψ, hn, hz⟩ := exists_normalized_zero hCE z q
  exact ⟨ψ, hn, hz, hamiltonian_nonneg hCE z q⟩

theorem eq_smul_exponentialVector_of_recurrence (g : Sector 1) (ψ : Carrier)
    (hrec : ∀ n : ℕ, ψ (n + 1) =
      (1 / ((n + 1 : ℕ) : ℂ)) • createSector n g (ψ n)) :
    ∃ c : ℂ, ψ = c • exponentialVector g := by
  obtain ⟨c, hc⟩ := NativePhotonPhysicalVacuum.zeroSector_eq_smul (ψ 0)
  refine ⟨c, ?_⟩
  apply lp.ext
  funext n
  change ψ n = c • exponentialSector g n
  induction n with
  | zero => simpa only [exponentialSector_zero] using hc
  | succ n ih =>
      rw [hrec n, ih, map_smul, exponentialSector_succ]
      exact smul_comm _ _ _

end
end RecognitionPhysics.Derivation.Foundation.NativePhotonCoherentGround
