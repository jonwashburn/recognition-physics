import RecognitionPhysics.Derivation.Foundation.NativePhotonFiniteSpanEnergy
import RecognitionPhysics.Derivation.Foundation.NativePhotonExponentialNumberCore
import RecognitionPhysics.Derivation.Foundation.NativePhotonGaussianNumberCore
import RecognitionPhysics.Derivation.Foundation.NativePhotonGraphCoreAdjoint
import RecognitionPhysics.Derivation.Foundation.NativePhotonUnitaryOperator
import RecognitionPhysics.Derivation.Foundation.NativePhotonNeumannPerturbation
import RecognitionPhysics.Derivation.Foundation.NativePhotonCoupledOperator

noncomputable section

set_option maxHeartbeats 1000000

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonWeylNumberGraphCore

open Filter LinearPMap
open NativePhotonPhysicalField NativePhotonCreation NativePhotonFockOperators
open NativePhotonNumberOperator NativePhotonVacuumBound
open NativePhotonFockNumberBounds NativePhotonExponentialVector
open NativePhotonExponentialEigenvector NativePhotonGaussianEmbedding
open NativePhotonGaussianFieldCore NativePhotonGaussianNumberCore
open NativePhotonGraphCore NativePhotonGraphCoreAdjoint
open NativePhotonExponentialNumberCore NativePhotonFiniteSpanEnergy
open NativePhotonUnitaryOperator NativePhotonNeumannPerturbation
open NativePhotonCoupledOperator
open RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativePhotonFiniteWeyl
open RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativePhotonExponentialTotality
open scoped BigOperators Topology InnerProductSpace

local instance (n : ℕ) : NormedSpace ℂ (Sector n) := inferInstance
local instance : NormedSpace ℂ Carrier := inferInstance

theorem numberDomain_le_creation (z : Sector 1) :
    numberOperator.domain ≤ (creation z).domain := by
  intro ψ hψ
  exact finiteNumber_mem_creation z ψ
    (numberOperator_hasFiniteNumber ⟨ψ, hψ⟩)

theorem numberDomain_le_annihilation (z : Sector 1) :
    numberOperator.domain ≤ (annihilation z).domain := by
  intro ψ hψ
  exact finiteNumber_mem_annihilation z ψ
    (numberOperator_hasFiniteNumber ⟨ψ, hψ⟩)

def creationOnNumber (z : Sector 1) :
    numberOperator.domain →ₗ[ℂ] Carrier :=
  (creation z).toFun.comp
    (Submodule.inclusion (numberDomain_le_creation z))

def annihilationOnNumber (z : Sector 1) :
    numberOperator.domain →ₗ[ℂ] Carrier :=
  (annihilation z).toFun.comp
    (Submodule.inclusion (numberDomain_le_annihilation z))

def fieldOnNumber (z : Sector 1) :
    numberOperator.domain →ₗ[ℂ] Carrier :=
  creationOnNumber z + annihilationOnNumber z

@[simp] theorem fieldOnNumber_apply (z : Sector 1)
    (ψ : numberOperator.domain) :
    fieldOnNumber z ψ =
      creation z ⟨(ψ : Carrier), numberDomain_le_creation z ψ.property⟩ +
      annihilation z ⟨(ψ : Carrier), numberDomain_le_annihilation z ψ.property⟩ :=
  rfl

theorem numberMoment_le_norm_product (ψ : numberOperator.domain) :
    numberMoment (ψ : Carrier) ≤ ‖(ψ : Carrier)‖ * ‖numberOperator ψ‖ := by
  rw [numberMoment_eq_inner]
  exact re_inner_le_norm (𝕜 := ℂ) (ψ : Carrier) (numberOperator ψ)

theorem annihilationOnNumber_norm_le (z : Sector 1)
    (ψ : numberOperator.domain) :
    ‖annihilationOnNumber z ψ‖ ≤
      ‖z‖ * (‖numberOperator ψ‖ + ‖(ψ : Carrier)‖) := by
  have hs := annihilation_norm_sq_le z (ψ : Carrier)
    (numberOperator_hasFiniteNumber ψ)
  have hm := numberMoment_le_norm_product ψ
  have hz : 0 ≤ ‖z‖ := norm_nonneg _
  have hN : 0 ≤ ‖numberOperator ψ‖ := norm_nonneg _
  have hp : 0 ≤ ‖(ψ : Carrier)‖ := norm_nonneg _
  have hsq : ‖annihilationOnNumber z ψ‖ ^ 2 ≤
      ‖z‖ ^ 2 * (‖numberOperator ψ‖ + ‖(ψ : Carrier)‖) ^ 2 := by
    change ‖annihilation z
      ⟨(ψ : Carrier), numberDomain_le_annihilation z ψ.property⟩‖ ^ 2 ≤ _
    calc
      _ ≤ ‖z‖ ^ 2 * numberMoment (ψ : Carrier) := hs
      _ ≤ ‖z‖ ^ 2 * (‖(ψ : Carrier)‖ * ‖numberOperator ψ‖) :=
        mul_le_mul_of_nonneg_left hm (sq_nonneg ‖z‖)
      _ ≤ ‖z‖ ^ 2 * (‖numberOperator ψ‖ + ‖(ψ : Carrier)‖) ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg ‖z‖)
        nlinarith
  apply (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg hz (add_nonneg hN hp))).mp
  simpa only [mul_pow] using hsq

theorem creationOnNumber_norm_le (z : Sector 1)
    (ψ : numberOperator.domain) :
    ‖creationOnNumber z ψ‖ ≤
      ‖z‖ * (‖numberOperator ψ‖ + ‖(ψ : Carrier)‖) := by
  have hs := creation_norm_sq_le z (ψ : Carrier)
    (numberOperator_hasFiniteNumber ψ)
  have hm := numberMoment_le_norm_product ψ
  have hz : 0 ≤ ‖z‖ := norm_nonneg _
  have hN : 0 ≤ ‖numberOperator ψ‖ := norm_nonneg _
  have hp : 0 ≤ ‖(ψ : Carrier)‖ := norm_nonneg _
  have hsq : ‖creationOnNumber z ψ‖ ^ 2 ≤
      ‖z‖ ^ 2 * (‖numberOperator ψ‖ + ‖(ψ : Carrier)‖) ^ 2 := by
    change ‖creation z
      ⟨(ψ : Carrier), numberDomain_le_creation z ψ.property⟩‖ ^ 2 ≤ _
    calc
      _ ≤ ‖z‖ ^ 2 *
          (numberMoment (ψ : Carrier) + ‖(ψ : Carrier)‖ ^ 2) := hs
      _ ≤ ‖z‖ ^ 2 *
          (‖(ψ : Carrier)‖ * ‖numberOperator ψ‖ +
            ‖(ψ : Carrier)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add hm le_rfl) (sq_nonneg ‖z‖)
      _ ≤ ‖z‖ ^ 2 * (‖numberOperator ψ‖ + ‖(ψ : Carrier)‖) ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg ‖z‖)
        nlinarith
  apply (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg hz (add_nonneg hN hp))).mp
  simpa only [mul_pow] using hsq

theorem fieldOnNumber_norm_le (z : Sector 1)
    (ψ : numberOperator.domain) :
    ‖fieldOnNumber z ψ‖ ≤
      (2 * ‖z‖) * ‖numberOperator ψ‖ +
        (2 * ‖z‖) * ‖(ψ : Carrier)‖ := by
  calc
    ‖fieldOnNumber z ψ‖ ≤
        ‖creationOnNumber z ψ‖ + ‖annihilationOnNumber z ψ‖ :=
      norm_add_le _ _
    _ ≤ ‖z‖ * (‖numberOperator ψ‖ + ‖(ψ : Carrier)‖) +
        ‖z‖ * (‖numberOperator ψ‖ + ‖(ψ : Carrier)‖) :=
      add_le_add (creationOnNumber_norm_le z ψ)
        (annihilationOnNumber_norm_le z ψ)
    _ = _ := by ring

theorem fieldOnNumber_symmetric (z : Sector 1)
    (ψ φ : numberOperator.domain) :
    inner ℂ (fieldOnNumber z ψ) (φ : Carrier) =
      inner ℂ (ψ : Carrier) (fieldOnNumber z φ) := by
  have h := NativePhotonFockShift.raising_isFormalAdjoint_lowering
    (fun n => createSector n z)
  have hc := h
    (Submodule.inclusion (numberDomain_le_creation z) ψ)
    (Submodule.inclusion (numberDomain_le_annihilation z) φ)
  have ha := h.symm
    (Submodule.inclusion (numberDomain_le_annihilation z) ψ)
    (Submodule.inclusion (numberDomain_le_creation z) φ)
  change inner ℂ (creationOnNumber z ψ) (φ : Carrier) =
    inner ℂ (ψ : Carrier) (annihilationOnNumber z φ) at hc
  change inner ℂ (annihilationOnNumber z ψ) (φ : Carrier) =
    inner ℂ (ψ : Carrier) (creationOnNumber z φ) at ha
  change inner ℂ
      (creationOnNumber z ψ + annihilationOnNumber z ψ) (φ : Carrier) =
    inner ℂ (ψ : Carrier)
      (creationOnNumber z φ + annihilationOnNumber z φ)
  rw [inner_add_left, inner_add_right, hc, ha, add_comm]

def shiftedNumber (z : Sector 1) (ψ : numberOperator.domain) : Carrier :=
  numberOperator ψ + fieldOnNumber z ψ +
    (‖z‖ ^ 2 : ℂ) • (ψ : Carrier)

theorem shiftedNumber_symmetric (z : Sector 1)
    (ψ φ : numberOperator.domain) :
    inner ℂ (shiftedNumber z ψ) (φ : Carrier) =
      inner ℂ (ψ : Carrier) (shiftedNumber z φ) := by
  have hN := RecognitionPhysics.Foundation.NativePhotonSectorOperator.operator_isFormalAdjoint_self
    numberSector numberSector_isSelfAdjoint ψ φ
  have hz : (starRingEnd ℂ) (‖z‖ ^ 2 : ℂ) = (‖z‖ ^ 2 : ℂ) :=
    by rw [map_pow, Complex.conj_ofReal]
  change inner ℂ (numberOperator ψ) (φ : Carrier) =
    inner ℂ (ψ : Carrier) (numberOperator φ) at hN
  simp only [shiftedNumber, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right, hN,
    fieldOnNumber_symmetric, hz]

theorem exponentialVector_number_inner (f g : Sector 1) :
    inner ℂ (exponentialVector f)
      (numberOperator
        ⟨exponentialVector g, exponentialVector_mem_numberOperator g⟩) =
      inner ℂ f g *
        inner ℂ (exponentialVector f) (exponentialVector g) := by
  rw [numberOperator_exponential, exponentialCreation_pairing]
  simp only [parallel, inner_conj_symm]

theorem fullWeyl_exponentialVector_mem_numberOperator
    (z g : Sector 1) :
    fullWeyl z (exponentialVector g) ∈ numberOperator.domain := by
  rw [fullWeyl_generator]
  exact numberOperator.domain.smul_mem (amplitude z g)
    (exponentialVector_mem_numberOperator (g + z))

theorem fullWeyl_exponentialVector_number_inner (z f g : Sector 1) :
    inner ℂ (fullWeyl z (exponentialVector f))
      (numberOperator
        ⟨fullWeyl z (exponentialVector g),
          fullWeyl_exponentialVector_mem_numberOperator z g⟩) =
      inner ℂ (f + z) (g + z) *
        inner ℂ (exponentialVector f) (exponentialVector g) := by
  have hv :
      (⟨fullWeyl z (exponentialVector g),
        fullWeyl_exponentialVector_mem_numberOperator z g⟩ :
          numberOperator.domain) =
      amplitude z g •
        (⟨exponentialVector (g + z),
          exponentialVector_mem_numberOperator (g + z)⟩ :
            numberOperator.domain) := by
    apply Subtype.ext
    exact fullWeyl_generator z g
  have hN := congrArg numberOperator.toFun hv
  rw [_root_.map_smul] at hN
  change numberOperator.toFun
      ⟨fullWeyl z (exponentialVector g),
        fullWeyl_exponentialVector_mem_numberOperator z g⟩ =
    amplitude z g • numberOperator.toFun
      ⟨exponentialVector (g + z),
        exponentialVector_mem_numberOperator (g + z)⟩ at hN
  have hgram := (fullWeyl z).inner_map_map
    (exponentialVector f) (exponentialVector g)
  simp only [fullWeyl_generator, inner_smul_left, inner_smul_right] at hgram
  change inner ℂ (fullWeyl z (exponentialVector f))
      (numberOperator.toFun
        ⟨fullWeyl z (exponentialVector g),
          fullWeyl_exponentialVector_mem_numberOperator z g⟩) = _
  have hk := exponentialVector_number_inner (f + z) (g + z)
  change inner ℂ (exponentialVector (f + z))
      (numberOperator.toFun
        ⟨exponentialVector (g + z),
          exponentialVector_mem_numberOperator (g + z)⟩) = _ at hk
  rw [hN, fullWeyl_generator, inner_smul_left, inner_smul_right, hk]
  calc
    _ = inner ℂ (f + z) (g + z) *
        (amplitude z g * ((starRingEnd ℂ) (amplitude z f) *
          inner ℂ (exponentialVector (f + z))
            (exponentialVector (g + z)))) := by ring
    _ = _ := by rw [hgram]

theorem shifted_generator_number_kernel (z f g : Sector 1) :
    inner ℂ (fullWeyl z (exponentialVector f))
        (numberOperator
          ⟨fullWeyl z (exponentialVector g),
            fullWeyl_exponentialVector_mem_numberOperator z g⟩) =
      inner ℂ (exponentialVector f)
        (numberOperator
          ⟨exponentialVector g, exponentialVector_mem_numberOperator g⟩) +
      inner ℂ (exponentialVector f)
        (annihilation z
          ⟨exponentialVector g, exponentialVector_mem_annihilation g z⟩) +
      inner ℂ
        (annihilation z
          ⟨exponentialVector f, exponentialVector_mem_annihilation f z⟩)
        (exponentialVector g) +
      (‖z‖ ^ 2 : ℂ) *
        inner ℂ (exponentialVector f) (exponentialVector g) := by
  rw [fullWeyl_exponentialVector_number_inner,
    exponentialVector_number_inner, annihilation_exponentialVector,
    annihilation_exponentialVector, inner_smul_right, inner_smul_left,
    inner_conj_symm]
  simp only [inner_add_left, inner_add_right,
    inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal]
  ring

def numberSynthesis : Coefficients →ₗ[ℂ] numberOperator.domain :=
  domainSynthesis numberOperator exponentialVector
    exponentialVector_mem_numberOperator

def weylNumberSynthesis (z : Sector 1) :
    Coefficients →ₗ[ℂ] numberOperator.domain :=
  domainSynthesis numberOperator
    (fun g => fullWeyl z (exponentialVector g))
    (fullWeyl_exponentialVector_mem_numberOperator z)

def numberAnnihilationSynthesis (z : Sector 1) :
    Coefficients →ₗ[ℂ] (annihilation z).domain :=
  domainSynthesis (annihilation z) exponentialVector
    (fun g => exponentialVector_mem_annihilation g z)

def numberCreationSynthesis (z : Sector 1) :
    Coefficients →ₗ[ℂ] (creation z).domain :=
  domainSynthesis (creation z) exponentialVector
    (fun g => exponentialVector_mem_creation g z)

@[simp] theorem numberSynthesis_coe (a : Coefficients) :
    (numberSynthesis a : Carrier) = synthesis a :=
  domainSynthesis_coe _ _ _ a

@[simp] theorem weylNumberSynthesis_coe (z : Sector 1)
    (a : Coefficients) :
    (weylNumberSynthesis z a : Carrier) = fullWeyl z (synthesis a) := by
  exact (domainSynthesis_coe _ _ _ a).trans (fullWeyl_synthesis z a).symm

@[simp] theorem numberAnnihilationSynthesis_coe (z : Sector 1)
    (a : Coefficients) :
    (numberAnnihilationSynthesis z a : Carrier) = synthesis a :=
  domainSynthesis_coe _ _ _ a

@[simp] theorem numberCreationSynthesis_coe (z : Sector 1)
    (a : Coefficients) :
    (numberCreationSynthesis z a : Carrier) = synthesis a :=
  domainSynthesis_coe _ _ _ a

theorem fullWeyl_synthesis_mem_numberOperator (z : Sector 1)
    (a : Coefficients) :
    fullWeyl z (synthesis a) ∈ numberOperator.domain := by
  rw [← weylNumberSynthesis_coe z a]
  exact (weylNumberSynthesis z a).property

theorem fullWeyl_synthesis_number_pairing (z : Sector 1)
    (a b : Coefficients) :
    inner ℂ (fullWeyl z (synthesis a))
        (numberOperator (weylNumberSynthesis z b)) =
      inner ℂ (synthesis a) (numberOperator (numberSynthesis b)) +
      inner ℂ (synthesis a)
        (annihilation z (numberAnnihilationSynthesis z b)) +
      inner ℂ (annihilation z (numberAnnihilationSynthesis z a))
        (synthesis b) +
      (‖z‖ ^ 2 : ℂ) * inner ℂ (synthesis a) (synthesis b) := by
  classical
  rw [fullWeyl_synthesis]
  simp only [weylNumberSynthesis, numberSynthesis,
    numberAnnihilationSynthesis, apply_domainSynthesis, synthesis,
    inner_linearCombination]
  have hk : crossSum a b
      (fun f g => inner ℂ (fullWeyl z (exponentialVector f))
        (numberOperator
          ⟨fullWeyl z (exponentialVector g),
            fullWeyl_exponentialVector_mem_numberOperator z g⟩)) =
      crossSum a b (fun f g =>
        inner ℂ (exponentialVector f)
          (numberOperator
            ⟨exponentialVector g, exponentialVector_mem_numberOperator g⟩) +
        inner ℂ (exponentialVector f)
          (annihilation z
            ⟨exponentialVector g, exponentialVector_mem_annihilation g z⟩) +
        inner ℂ
          (annihilation z
            ⟨exponentialVector f, exponentialVector_mem_annihilation f z⟩)
          (exponentialVector g) +
        (‖z‖ ^ 2 : ℂ) *
          inner ℂ (exponentialVector f) (exponentialVector g)) := by
    congr 1
    funext f g
    exact shifted_generator_number_kernel z f g
  simpa only [crossSum_add, crossSum_const_mul] using hk

theorem fieldOnNumber_numberSynthesis (z : Sector 1) (b : Coefficients) :
    fieldOnNumber z (numberSynthesis b) =
      creation z (numberCreationSynthesis z b) +
        annihilation z (numberAnnihilationSynthesis z b) := by
  have hc : Submodule.inclusion (numberDomain_le_creation z)
      (numberSynthesis b) = numberCreationSynthesis z b := by
    apply Subtype.ext
    rw [Submodule.coe_inclusion, numberSynthesis_coe,
      numberCreationSynthesis_coe]
  have ha : Submodule.inclusion (numberDomain_le_annihilation z)
      (numberSynthesis b) = numberAnnihilationSynthesis z b := by
    apply Subtype.ext
    rw [Submodule.coe_inclusion, numberSynthesis_coe,
      numberAnnihilationSynthesis_coe]
  simp only [fieldOnNumber, creationOnNumber, annihilationOnNumber,
    LinearMap.add_apply, LinearMap.comp_apply]
  exact congrArg₂ (· + ·)
    (congrArg (creation z).toFun hc)
    (congrArg (annihilation z).toFun ha)

theorem synthesis_creation_pairing (z : Sector 1) (a b : Coefficients) :
    inner ℂ (synthesis a) (creation z (numberCreationSynthesis z b)) =
      inner ℂ (annihilation z (numberAnnihilationSynthesis z a))
        (synthesis b) := by
  have hc := NativePhotonFockShift.raising_isFormalAdjoint_lowering
    (fun n => createSector n z)
    (numberCreationSynthesis z b)
    (numberAnnihilationSynthesis z a)
  rw [numberAnnihilationSynthesis_coe,
    numberCreationSynthesis_coe] at hc
  simpa only [inner_conj_symm] using congrArg (starRingEnd ℂ) hc

theorem synthesis_shiftedNumber_pairing (z : Sector 1)
    (a b : Coefficients) :
    inner ℂ (synthesis a) (shiftedNumber z (numberSynthesis b)) =
      inner ℂ (synthesis a) (numberOperator (numberSynthesis b)) +
      inner ℂ (synthesis a)
        (annihilation z (numberAnnihilationSynthesis z b)) +
      inner ℂ (annihilation z (numberAnnihilationSynthesis z a))
        (synthesis b) +
      (‖z‖ ^ 2 : ℂ) * inner ℂ (synthesis a) (synthesis b) := by
  rw [shiftedNumber, fieldOnNumber_numberSynthesis]
  simp only [inner_add_right, inner_smul_right,
    numberSynthesis_coe]
  rw [synthesis_creation_pairing]
  ring

def displacedNumber (z : Sector 1) : Carrier →ₗ.[ℂ] Carrier :=
  conjugate (fullWeyl z).symm numberOperator

@[simp] theorem displacedNumber_mem_domain (z : Sector 1) (ψ : Carrier) :
    ψ ∈ (displacedNumber z).domain ↔
      fullWeyl z ψ ∈ numberOperator.domain := Iff.rfl

theorem displacedNumber_apply (z : Sector 1)
    (ψ : (displacedNumber z).domain) :
    displacedNumber z ψ = (fullWeyl z).symm
      (numberOperator ⟨fullWeyl z (ψ : Carrier), ψ.property⟩) := rfl

theorem displacedNumber_isSelfAdjoint (z : Sector 1) :
    IsSelfAdjoint (displacedNumber z) :=
  conjugate_isSelfAdjoint _ _ numberOperator_isSelfAdjoint

def shiftedNumberOperator (z : Sector 1) : Carrier →ₗ.[ℂ] Carrier :=
  perturbed numberOperator
    (fieldOnNumber z +
      (‖z‖ ^ 2 : ℂ) • numberOperator.domain.subtype)

@[simp] theorem shiftedNumberOperator_apply (z : Sector 1)
    (ψ : numberOperator.domain) :
    shiftedNumberOperator z ψ = shiftedNumber z ψ := by
  change numberOperator ψ +
      (fieldOnNumber z ψ + (‖z‖ ^ 2 : ℂ) • (ψ : Carrier)) =
    numberOperator ψ + fieldOnNumber z ψ +
      (‖z‖ ^ 2 : ℂ) • (ψ : Carrier)
  abel

theorem shiftedNumberOperator_isFormalAdjoint (z : Sector 1) :
    (shiftedNumberOperator z).IsFormalAdjoint
      (shiftedNumberOperator z) := by
  intro ψ φ
  simpa only [shiftedNumberOperator_apply] using
    shiftedNumber_symmetric z ψ φ

theorem displacedNumber_synthesis (z : Sector 1) (b : Coefficients) :
    displacedNumber z
      ⟨synthesis b, fullWeyl_synthesis_mem_numberOperator z b⟩ =
      shiftedNumberOperator z (numberSynthesis b) := by
  let v := displacedNumber z
    ⟨synthesis b, fullWeyl_synthesis_mem_numberOperator z b⟩
  let w := shiftedNumberOperator z (numberSynthesis b)
  change v = w
  apply ext_inner_left ℂ
  have he : (fun x : Carrier => inner ℂ x v) =
      (fun x : Carrier => inner ℂ x w) := by
    apply exponentialSpan_subtype_dense.equalizer
      (continuous_id.inner continuous_const)
      (continuous_id.inner continuous_const)
    funext x
    rcases x with ⟨x, a, rfl⟩
    change inner ℂ (synthesis a) v = inner ℂ (synthesis a) w
    have hb :
        (⟨fullWeyl z (synthesis b),
          fullWeyl_synthesis_mem_numberOperator z b⟩ :
            numberOperator.domain) = weylNumberSynthesis z b :=
      Subtype.ext (weylNumberSynthesis_coe z b).symm
    dsimp [v, w]
    rw [displacedNumber_apply, hb, inner_map_right,
      shiftedNumberOperator_apply]
    have hp := fullWeyl_synthesis_number_pairing z a b
    have hs := synthesis_shiftedNumber_pairing z a b
    exact hp.trans hs.symm
  exact fun x => congrFun he x

theorem exists_exponential_number_graph_sequence
    (ψ : numberOperator.domain) :
    ∃ u : ℕ → numberOperator.domain,
      (∀ k, (u k : Carrier) ∈ exponentialSpan) ∧
      Tendsto (fun k => (u k : Carrier)) atTop (𝓝 (ψ : Carrier)) ∧
      Tendsto (fun k => numberOperator (u k)) atTop
        (𝓝 (numberOperator ψ)) := by
  classical
  have hc : numberGraphPoint ψ ∈
      closure (exponentialNumberGraph : Set (Carrier × Carrier)) :=
    numberGraphPoint_mem_exponentialNumberGraph_closure ψ
  obtain ⟨p, hp, ht⟩ := mem_closure_iff_seq_limit.mp hc
  have hex (k : ℕ) : ∃ v : numberOperator.domain,
      (v : Carrier) ∈ exponentialSpan ∧ numberGraphPoint v = p k := by
    obtain ⟨v, hv⟩ :=
      (LinearPMap.mem_graph_iff' numberOperator).mp (hp k).1
    refine ⟨v, ?_, hv⟩
    have hm := (hp k).2
    change (p k).1 ∈ exponentialSpan at hm
    simpa only [← hv] using hm
  choose u hu he using hex
  have he' : p = fun k => numberGraphPoint (u k) :=
    funext fun k => (he k).symm
  rw [he'] at ht
  exact ⟨u, hu, ht.fst_nhds, ht.snd_nhds⟩

theorem shiftedNumberOperator_le_displacedNumber (z : Sector 1) :
    shiftedNumberOperator z ≤ displacedNumber z := by
  apply LinearPMap.le_of_le_graph
  intro p hp
  obtain ⟨ψ, rfl⟩ :=
    (LinearPMap.mem_graph_iff' (shiftedNumberOperator z)).mp hp
  obtain ⟨u, hu, h0, hN⟩ := exists_exponential_number_graph_sequence ψ
  have hF : Tendsto (fun k => fieldOnNumber z (u k)) atTop
      (𝓝 (fieldOnNumber z ψ)) := by
    apply relative_value_tendsto numberOperator (fieldOnNumber z)
      (2 * ‖z‖) (2 * ‖z‖) (fieldOnNumber_norm_le z) u ψ h0 hN
  have hS : Tendsto (fun k => shiftedNumberOperator z (u k)) atTop
      (𝓝 (shiftedNumberOperator z ψ)) := by
    simpa only [shiftedNumberOperator_apply, shiftedNumber] using
      (hN.add hF).add (h0.const_smul (‖z‖ ^ 2 : ℂ))
  have hc : _root_.IsClosed
      ((displacedNumber z).graph : Set (Carrier × Carrier)) :=
    (displacedNumber_isSelfAdjoint z).isClosed
  apply hc.mem_of_tendsto (h0.prodMk_nhds hS)
  apply Eventually.of_forall
  intro k
  obtain ⟨a, ha⟩ := hu k
  have he : u k = numberSynthesis a :=
    Subtype.ext (ha.symm.trans (numberSynthesis_coe a).symm)
  rw [he, numberSynthesis_coe]
  rw [← displacedNumber_synthesis z a]
  exact (displacedNumber z).mem_graph
    ⟨synthesis a, fullWeyl_synthesis_mem_numberOperator z a⟩

theorem fullWeyl_mem_numberOperator (z : Sector 1)
    (ψ : numberOperator.domain) :
    fullWeyl z (ψ : Carrier) ∈ numberOperator.domain := by
  have hle := shiftedNumberOperator_le_displacedNumber z
  have hs : (ψ : Carrier) ∈ (shiftedNumberOperator z).domain := by
    change (ψ : Carrier) ∈ numberOperator.domain
    exact ψ.property
  have hd : (ψ : Carrier) ∈ (displacedNumber z).domain := hle.1 hs
  exact (displacedNumber_mem_domain z (ψ : Carrier)).mp hd

theorem fullWeyl_mem_numberOperator_iff (z : Sector 1) (ψ : Carrier) :
    fullWeyl z ψ ∈ numberOperator.domain ↔
      ψ ∈ numberOperator.domain := by
  constructor
  · intro hψ
    have hback := fullWeyl_mem_numberOperator (-z)
      ⟨fullWeyl z ψ, hψ⟩
    rw [fullWeyl_comp, cocycle_neg_left, one_smul,
      neg_add_cancel, fullWeyl_zero] at hback
    exact hback
  · intro hψ
    exact fullWeyl_mem_numberOperator z ⟨ψ, hψ⟩

theorem numberOperator_fullWeyl (z : Sector 1)
    (ψ : numberOperator.domain) :
    numberOperator
        ⟨fullWeyl z (ψ : Carrier),
          (fullWeyl_mem_numberOperator_iff z ψ).mpr ψ.property⟩ =
      fullWeyl z (shiftedNumber z ψ) := by
  let u : (displacedNumber z).domain :=
    ⟨(ψ : Carrier), fullWeyl_mem_numberOperator z ψ⟩
  have he : shiftedNumberOperator z ψ = displacedNumber z u :=
    (shiftedNumberOperator_le_displacedNumber z).2 rfl
  have hd := displacedNumber_apply z u
  have h := congrArg (fullWeyl z)
    ((shiftedNumberOperator_apply z ψ).symm.trans (he.trans hd))
  simpa only [LinearIsometryEquiv.apply_symm_apply] using h.symm

end RecognitionPhysics.Derivation.Foundation.NativePhotonWeylNumberGraphCore

end
