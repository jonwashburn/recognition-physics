import RecognitionPhysics.Derivation.Foundation.NativePhotonCoherentEnergyKernel
import RecognitionPhysics.Derivation.Foundation.NativePhotonCoherentExpectation

noncomputable section

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonFiniteSpanEnergy

open NativePhotonPhysicalField NativePhotonExponentialVector
open NativePhotonExponentialEigenvector NativePhotonFockOperators
open NativePhotonCoherentEnergyKernel NativePhotonCoherentExpectation
open NativePhotonWeightedInsertion NativePhotonAnnihilationEnergy
open RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativePhotonFiniteWeyl
open RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativePhotonExponentialTotality
open scoped BigOperators InnerProductSpace

local instance (n : ℕ) : NormedSpace ℂ (Sector n) := inferInstance
local instance : NormedSpace ℂ Carrier := inferInstance

def domainSynthesis (T : Carrier →ₗ.[ℂ] Carrier)
    (v : Sector 1 → Carrier) (hv : ∀ g, v g ∈ T.domain) :
    Coefficients →ₗ[ℂ] T.domain :=
  Finsupp.linearCombination ℂ (fun g => ⟨v g, hv g⟩)

theorem domainSynthesis_coe (T : Carrier →ₗ.[ℂ] Carrier)
    (v : Sector 1 → Carrier) (hv : ∀ g, v g ∈ T.domain)
    (a : Coefficients) :
    (domainSynthesis T v hv a : Carrier) = Finsupp.linearCombination ℂ v a := by
  classical
  simp only [domainSynthesis, Finsupp.linearCombination_apply, Finsupp.sum,
    Submodule.coe_sum, Submodule.coe_smul]

theorem apply_domainSynthesis (T : Carrier →ₗ.[ℂ] Carrier)
    (v : Sector 1 → Carrier) (hv : ∀ g, v g ∈ T.domain)
    (a : Coefficients) :
    T (domainSynthesis T v hv a) =
      Finsupp.linearCombination ℂ (fun g => T ⟨v g, hv g⟩) a := by
  classical
  change T.toFun (domainSynthesis T v hv a) = _
  simp only [domainSynthesis, Finsupp.linearCombination_apply, Finsupp.sum,
    map_sum, map_smul]
  simp only [LinearPMap.toFun_eq_coe]

def freeSynthesis {CE : ℝ} (hCE : 0 ≤ CE) :
    Coefficients →ₗ[ℂ] (freeEnergy hCE).domain :=
  domainSynthesis (freeEnergy hCE) exponentialVector
    (exponentialVector_mem_freeEnergy hCE)

def weylFreeSynthesis {CE : ℝ} (hCE : 0 ≤ CE) (z : Sector 1) :
    Coefficients →ₗ[ℂ] (freeEnergy hCE).domain :=
  domainSynthesis (freeEnergy hCE) (fun g => fullWeyl z (exponentialVector g))
    (fullWeyl_exponentialVector_mem_freeEnergy hCE z)

def annihilationSynthesis {CE : ℝ} (hCE : 0 ≤ CE) (z : Sector 1) :
    Coefficients →ₗ[ℂ] (annihilation (energy hCE 1 z)).domain :=
  domainSynthesis (annihilation (energy hCE 1 z)) exponentialVector
    (fun g => exponentialVector_mem_annihilation g (energy hCE 1 z))

@[simp] theorem freeSynthesis_coe {CE : ℝ} (hCE : 0 ≤ CE) (a : Coefficients) :
    (freeSynthesis hCE a : Carrier) = synthesis a :=
  domainSynthesis_coe _ _ _ a

@[simp] theorem annihilationSynthesis_coe {CE : ℝ} (hCE : 0 ≤ CE)
    (z : Sector 1) (a : Coefficients) :
    (annihilationSynthesis hCE z a : Carrier) = synthesis a :=
  domainSynthesis_coe _ _ _ a

theorem fullWeyl_synthesis (z : Sector 1) (a : Coefficients) :
    fullWeyl z (synthesis a) =
      Finsupp.linearCombination ℂ (fun g => fullWeyl z (exponentialVector g)) a := by
  classical
  simp only [synthesis, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul]

@[simp] theorem weylFreeSynthesis_coe {CE : ℝ} (hCE : 0 ≤ CE)
    (z : Sector 1) (a : Coefficients) :
    (weylFreeSynthesis hCE z a : Carrier) = fullWeyl z (synthesis a) := by
  exact (domainSynthesis_coe _ _ _ a).trans (fullWeyl_synthesis z a).symm

theorem synthesis_mem_freeEnergy {CE : ℝ} (hCE : 0 ≤ CE) (a : Coefficients) :
    synthesis a ∈ (freeEnergy hCE).domain := by
  rw [← freeSynthesis_coe hCE a]
  exact (freeSynthesis hCE a).property

theorem fullWeyl_synthesis_mem_freeEnergy {CE : ℝ} (hCE : 0 ≤ CE)
    (z : Sector 1) (a : Coefficients) :
    fullWeyl z (synthesis a) ∈ (freeEnergy hCE).domain := by
  rw [← weylFreeSynthesis_coe hCE z a]
  exact (weylFreeSynthesis hCE z a).property

theorem synthesis_mem_source_annihilation {CE : ℝ} (hCE : 0 ≤ CE)
    (z : Sector 1) (a : Coefficients) :
    synthesis a ∈ (annihilation (energy hCE 1 z)).domain := by
  rw [← annihilationSynthesis_coe hCE z a]
  exact (annihilationSynthesis hCE z a).property

def crossSum (a b : Coefficients) (K : Sector 1 → Sector 1 → ℂ) : ℂ :=
  ∑ f ∈ a.support, ∑ g ∈ b.support, star (a f) * (b g * K f g)

theorem inner_linearCombination (v w : Sector 1 → Carrier) (a b : Coefficients) :
    inner ℂ (Finsupp.linearCombination ℂ v a) (Finsupp.linearCombination ℂ w b) =
      crossSum a b (fun f g => inner ℂ (v f) (w g)) := by
  classical
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum,
    inner_smul_left, inner_smul_right, crossSum, starRingEnd_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro f hf
  apply Finset.sum_congr rfl
  intro g hg
  ring

theorem crossSum_add (a b : Coefficients) (K L : Sector 1 → Sector 1 → ℂ) :
    crossSum a b (fun f g => K f g + L f g) = crossSum a b K + crossSum a b L := by
  classical
  simp only [crossSum, mul_add, Finset.sum_add_distrib]

theorem crossSum_const_mul (a b : Coefficients) (c : ℂ)
    (K : Sector 1 → Sector 1 → ℂ) :
    crossSum a b (fun f g => c * K f g) = c * crossSum a b K := by
  classical
  simp only [crossSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro f hf
  apply Finset.sum_congr rfl
  intro g hg
  ring

private theorem shifted_generator_kernel {CE : ℝ} (hCE : 0 ≤ CE)
    (z f g : Sector 1) :
    inner ℂ (fullWeyl z (exponentialVector f))
        (freeEnergy hCE ⟨fullWeyl z (exponentialVector g),
          fullWeyl_exponentialVector_mem_freeEnergy hCE z g⟩) =
      inner ℂ (exponentialVector f)
        (freeEnergy hCE ⟨exponentialVector g, exponentialVector_mem_freeEnergy hCE g⟩) +
      inner ℂ (exponentialVector f)
        (annihilation (energy hCE 1 z)
          ⟨exponentialVector g, exponentialVector_mem_annihilation g (energy hCE 1 z)⟩) +
      inner ℂ (annihilation (energy hCE 1 z)
          ⟨exponentialVector f, exponentialVector_mem_annihilation f (energy hCE 1 z)⟩)
        (exponentialVector g) +
      (‖sqrtOnePhoton hCE z‖ ^ 2 : ℂ) *
        inner ℂ (exponentialVector f) (exponentialVector g) := by
  have hz := (energy_isSelfAdjoint hCE 1).isSymmetric z g
  change inner ℂ (energy hCE 1 z) g = inner ℂ z (energy hCE 1 g) at hz
  rw [fullWeyl_exponentialVector_freeEnergy_inner,
    exponentialVector_freeEnergy_inner, annihilation_exponentialVector,
    annihilation_exponentialVector, inner_smul_right, inner_smul_left,
    inner_conj_symm]
  simp only [map_add, inner_add_left, inner_add_right]
  rw [← hz, inner_energy_self]
  push_cast
  ring

theorem fullWeyl_synthesis_energy_pairing {CE : ℝ} (hCE : 0 ≤ CE)
    (z : Sector 1) (a b : Coefficients) :
    inner ℂ (fullWeyl z (synthesis a)) (freeEnergy hCE (weylFreeSynthesis hCE z b)) =
      inner ℂ (synthesis a) (freeEnergy hCE (freeSynthesis hCE b)) +
      inner ℂ (synthesis a)
        (annihilation (energy hCE 1 z) (annihilationSynthesis hCE z b)) +
      inner ℂ (annihilation (energy hCE 1 z) (annihilationSynthesis hCE z a))
        (synthesis b) +
      (‖sqrtOnePhoton hCE z‖ ^ 2 : ℂ) * inner ℂ (synthesis a) (synthesis b) := by
  classical
  rw [fullWeyl_synthesis]
  simp only [weylFreeSynthesis, freeSynthesis,
    annihilationSynthesis, apply_domainSynthesis, synthesis, inner_linearCombination]
  have hk : crossSum a b
      (fun f g => inner ℂ (fullWeyl z (exponentialVector f))
        (freeEnergy hCE ⟨fullWeyl z (exponentialVector g),
          fullWeyl_exponentialVector_mem_freeEnergy hCE z g⟩)) =
      crossSum a b (fun f g =>
        inner ℂ (exponentialVector f)
          (freeEnergy hCE ⟨exponentialVector g, exponentialVector_mem_freeEnergy hCE g⟩) +
        inner ℂ (exponentialVector f)
          (annihilation (energy hCE 1 z)
            ⟨exponentialVector g, exponentialVector_mem_annihilation g (energy hCE 1 z)⟩) +
        inner ℂ (annihilation (energy hCE 1 z)
            ⟨exponentialVector f, exponentialVector_mem_annihilation f (energy hCE 1 z)⟩)
          (exponentialVector g) +
        (‖sqrtOnePhoton hCE z‖ ^ 2 : ℂ) *
          inner ℂ (exponentialVector f) (exponentialVector g)) := by
    congr 1
    funext f g
    exact shifted_generator_kernel hCE z f g
  simpa only [crossSum_add, crossSum_const_mul] using hk

theorem fullWeyl_synthesis_energy_shift {CE : ℝ} (hCE : 0 ≤ CE)
    (z : Sector 1) (a : Coefficients) :
    energyMoment hCE (fullWeyl z (synthesis a)) =
      energyMoment hCE (synthesis a) +
      2 * (inner ℂ (synthesis a)
        (annihilation (energy hCE 1 z) (annihilationSynthesis hCE z a))).re +
      ‖sqrtOnePhoton hCE z‖ ^ 2 * ‖synthesis a‖ ^ 2 := by
  have hs := congrArg Complex.re (fullWeyl_synthesis_energy_pairing hCE z a a)
  have hw := energyMoment_eq_inner hCE (weylFreeSynthesis hCE z a)
  have hb := energyMoment_eq_inner hCE (freeSynthesis hCE a)
  rw [weylFreeSynthesis_coe] at hw
  rw [freeSynthesis_coe] at hb
  have hc : (inner ℂ
      (annihilation (energy hCE 1 z) (annihilationSynthesis hCE z a))
      (synthesis a)).re =
      (inner ℂ (synthesis a)
        (annihilation (energy hCE 1 z) (annihilationSynthesis hCE z a))).re := by
    rw [← inner_conj_symm]
    rfl
  simp only [Complex.add_re] at hs
  rw [hc, inner_self_eq_norm_sq_to_K] at hs
  simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hs
  rw [hw, hb]
  linarith

theorem exponentialSpan_mem_freeEnergy {CE : ℝ} (hCE : 0 ≤ CE)
    (ψ : exponentialSpan) : (ψ : Carrier) ∈ (freeEnergy hCE).domain := by
  rcases ψ with ⟨ψ, a, rfl⟩
  exact synthesis_mem_freeEnergy hCE a

theorem fullWeyl_exponentialSpan_mem_freeEnergy {CE : ℝ} (hCE : 0 ≤ CE)
    (z : Sector 1) (ψ : exponentialSpan) :
    fullWeyl z (ψ : Carrier) ∈ (freeEnergy hCE).domain := by
  rcases ψ with ⟨ψ, a, rfl⟩
  exact fullWeyl_synthesis_mem_freeEnergy hCE z a

theorem fullWeyl_exponentialSpan_energy_shift {CE : ℝ} (hCE : 0 ≤ CE)
    (z : Sector 1) (ψ : exponentialSpan) :
    ∃ hψ : (ψ : Carrier) ∈ (annihilation (energy hCE 1 z)).domain,
      energyMoment hCE (fullWeyl z (ψ : Carrier)) =
        energyMoment hCE (ψ : Carrier) +
        2 * (inner ℂ (ψ : Carrier)
          (annihilation (energy hCE 1 z) ⟨(ψ : Carrier), hψ⟩)).re +
        ‖sqrtOnePhoton hCE z‖ ^ 2 * ‖(ψ : Carrier)‖ ^ 2 := by
  rcases ψ with ⟨ψ, a, rfl⟩
  refine ⟨synthesis_mem_source_annihilation hCE z a, ?_⟩
  have hd :
      (⟨synthesis a, synthesis_mem_source_annihilation hCE z a⟩ :
        (annihilation (energy hCE 1 z)).domain) = annihilationSynthesis hCE z a := by
    apply Subtype.ext
    exact (annihilationSynthesis_coe hCE z a).symm
  rw [hd]
  exact fullWeyl_synthesis_energy_shift hCE z a

end RecognitionPhysics.Derivation.Foundation.NativePhotonFiniteSpanEnergy

end
