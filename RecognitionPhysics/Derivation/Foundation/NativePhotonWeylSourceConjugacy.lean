import RecognitionPhysics.Derivation.Foundation.NativePhotonExponentialOperatorCore
import RecognitionPhysics.Derivation.Foundation.NativePhotonUnitaryOperator
import RecognitionPhysics.Derivation.Foundation.NativePhotonCoupledOperator
import RecognitionPhysics.Derivation.Foundation.NativePhotonFockEvolution

set_option maxHeartbeats 800000
noncomputable section
namespace RecognitionPhysics.Derivation.Foundation.NativePhotonWeylSourceConjugacy

open Filter LinearPMap
open NativePhotonPhysicalField NativePhotonCreation NativePhotonFockOperators
open NativePhotonWeightedInsertion NativePhotonFieldRelativeBound
open NativePhotonSourceHamiltonian NativePhotonCoupledOperator
open NativePhotonGraphCore NativePhotonFiniteSpanEnergy
open NativePhotonExponentialEnergyDensity NativePhotonExponentialOperatorCore
open NativePhotonUnitaryOperator NativePhotonFockEvolution
open RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativePhotonFiniteWeyl
open RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativePhotonExponentialTotality
open scoped Topology InnerProductSpace

local instance : NormedSpace ℂ Carrier := inferInstance

def displaced {CE : ℝ} (hCE : 0 ≤ CE) (z : Sector 1) : Carrier →ₗ.[ℂ] Carrier :=
  conjugate (fullWeyl z).symm (freeEnergy hCE)

@[simp] theorem displaced_mem_domain {CE : ℝ} (hCE : 0 ≤ CE)
    (z : Sector 1) (ψ : Carrier) :
    ψ ∈ (displaced hCE z).domain ↔ fullWeyl z ψ ∈ (freeEnergy hCE).domain := Iff.rfl

theorem displaced_apply {CE : ℝ} (hCE : 0 ≤ CE) (z : Sector 1)
    (ψ : (displaced hCE z).domain) :
    displaced hCE z ψ = (fullWeyl z).symm
      (freeEnergy hCE ⟨fullWeyl z (ψ : Carrier), ψ.property⟩) := rfl

theorem displaced_isSelfAdjoint {CE : ℝ} (hCE : 0 ≤ CE) (z : Sector 1) :
    IsSelfAdjoint (displaced hCE z) :=
  conjugate_isSelfAdjoint _ _ (freeEnergy_isSelfAdjoint hCE)

private theorem source_pairing {CE : ℝ} (hCE : 0 ≤ CE) (z : Sector 1)
    (ψ φ : (freeEnergy hCE).domain) :
    inner ℂ (ψ : Carrier) (sourceFieldOnFree hCE z φ) =
      inner ℂ (ψ : Carrier) (sourceAnnihilationOnFree hCE z φ) +
      inner ℂ (sourceAnnihilationOnFree hCE z ψ) (φ : Carrier) := by
  have hp := (NativePhotonFockShift.raising_isFormalAdjoint_lowering
    (fun n => createSector n (energy hCE 1 z))).symm
    (Submodule.inclusion (freeEnergy_domain_le_source_annihilation hCE z) ψ)
    (Submodule.inclusion (freeEnergy_domain_le_source_creation hCE z) φ)
  change inner ℂ (sourceAnnihilationOnFree hCE z ψ) (φ : Carrier) =
    inner ℂ (ψ : Carrier) (sourceCreationOnFree hCE z φ) at hp
  change inner ℂ (ψ : Carrier)
    (sourceCreationOnFree hCE z φ + sourceAnnihilationOnFree hCE z φ) = _
  rw [inner_add_right, ← hp, add_comm]

private theorem sourceAnnihilation_synthesis {CE : ℝ} (hCE : 0 ≤ CE)
    (z : Sector 1) (a : Coefficients) :
    sourceAnnihilationOnFree hCE z (freeSynthesis hCE a) =
      annihilation (energy hCE 1 z) (annihilationSynthesis hCE z a) := by
  unfold sourceAnnihilationOnFree
  rw [LinearMap.comp_apply]
  apply congrArg (annihilation (energy hCE 1 z))
  apply Subtype.ext
  rw [Submodule.coe_inclusion, freeSynthesis_coe, annihilationSynthesis_coe]

theorem synthesis_hamiltonian_pairing {CE : ℝ} (hCE : 0 ≤ CE)
    (z : Sector 1) (a b : Coefficients) :
    inner ℂ (fullWeyl z (synthesis a)) (freeEnergy hCE (weylFreeSynthesis hCE z b)) =
      inner ℂ (synthesis a) (hamiltonian hCE z 1 (freeSynthesis hCE b)) := by
  have hp := source_pairing hCE z (freeSynthesis hCE a) (freeSynthesis hCE b)
  simp only [freeSynthesis_coe, sourceAnnihilation_synthesis] at hp
  have hh : inner ℂ (synthesis a) (hamiltonian hCE z 1 (freeSynthesis hCE b)) =
      inner ℂ (synthesis a) (freeEnergy hCE (freeSynthesis hCE b)) +
      inner ℂ (synthesis a) (sourceFieldOnFree hCE z (freeSynthesis hCE b)) +
      (‖sqrtOnePhoton hCE z‖ ^ 2 : ℂ) * inner ℂ (synthesis a) (synthesis b) := by
    rw [hamiltonian_apply]
    simp only [Complex.ofReal_one, one_smul, compensation, one_pow, one_mul,
      inner_add_right, inner_smul_right, freeSynthesis_coe, Complex.ofReal_pow]
  rw [fullWeyl_synthesis_energy_pairing, hh, hp]
  ring

theorem displaced_synthesis {CE : ℝ} (hCE : 0 ≤ CE) (z : Sector 1)
    (b : Coefficients) :
    displaced hCE z
      ⟨synthesis b, fullWeyl_synthesis_mem_freeEnergy hCE z b⟩ =
      hamiltonian hCE z 1 (freeSynthesis hCE b) := by
  let v := displaced hCE z
    ⟨synthesis b, fullWeyl_synthesis_mem_freeEnergy hCE z b⟩
  let w := hamiltonian hCE z 1 (freeSynthesis hCE b)
  change v = w
  apply ext_inner_left ℂ
  have he : (fun x : Carrier => inner ℂ x v) = (fun x : Carrier => inner ℂ x w) := by
    apply exponentialSpan_subtype_dense.equalizer
      (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)
    funext x
    rcases x with ⟨x, a, rfl⟩
    change inner ℂ (synthesis a) v = inner ℂ (synthesis a) w
    have hb :
        (⟨fullWeyl z (synthesis b), fullWeyl_synthesis_mem_freeEnergy hCE z b⟩ :
          (freeEnergy hCE).domain) = weylFreeSynthesis hCE z b :=
      Subtype.ext (weylFreeSynthesis_coe hCE z b).symm
    dsimp [v, w]
    rw [displaced_apply, hb, inner_map_right]
    exact synthesis_hamiltonian_pairing hCE z a b
  exact fun x => congrFun he x

theorem exists_exponential_graph_sequence {CE : ℝ} (hCE : 0 ≤ CE)
    (ψ : (freeEnergy hCE).domain) :
    ∃ u : ℕ → (freeEnergy hCE).domain,
      (∀ k, (u k : Carrier) ∈ exponentialSpan) ∧
      Tendsto (fun k => (u k : Carrier)) atTop (𝓝 (ψ : Carrier)) ∧
      Tendsto (fun k => freeEnergy hCE (u k)) atTop (𝓝 (freeEnergy hCE ψ)) := by
  classical
  have hc : graphPoint hCE ψ ∈ closure (exponentialGraph hCE : Set (Carrier × Carrier)) :=
    graphPoint_mem_exponentialGraph_closure hCE ψ
  obtain ⟨p, hp, ht⟩ := mem_closure_iff_seq_limit.mp hc
  have hex (k : ℕ) : ∃ v : (freeEnergy hCE).domain,
      (v : Carrier) ∈ exponentialSpan ∧ graphPoint hCE v = p k := by
    obtain ⟨v, hv⟩ := (LinearPMap.mem_graph_iff' (freeEnergy hCE)).mp (hp k).1
    refine ⟨v, ?_, hv⟩
    have hm := (hp k).2
    change (p k).1 ∈ exponentialSpan at hm
    simpa only [← hv] using hm
  choose u hu he using hex
  have he' : p = fun k => graphPoint hCE (u k) := funext fun k => (he k).symm
  rw [he'] at ht
  exact ⟨u, hu, ht.fst_nhds, ht.snd_nhds⟩

theorem hamiltonian_le_displaced {CE : ℝ} (hCE : 0 ≤ CE) (z : Sector 1) :
    hamiltonian hCE z 1 ≤ displaced hCE z := by
  apply LinearPMap.le_of_le_graph
  intro p hp
  obtain ⟨ψ, rfl⟩ := (LinearPMap.mem_graph_iff' (hamiltonian hCE z 1)).mp hp
  obtain ⟨u, hu, h0, hB⟩ := exists_exponential_graph_sequence hCE ψ
  have hF : Tendsto (fun k => sourceFieldOnFree hCE z (u k)) atTop
      (𝓝 (sourceFieldOnFree hCE z ψ)) := by
    apply relative_value_tendsto (freeEnergy hCE) (sourceFieldOnFree hCE z)
      1 (‖energy hCE 1 z‖ + ‖sqrtOnePhoton hCE z‖ ^ 2) ?_ u ψ h0 hB
    intro x
    simpa only [one_mul, div_one] using sourceField_norm_le hCE z x 1 zero_lt_one
  have hH : Tendsto (fun k => hamiltonian hCE z 1 (u k)) atTop
      (𝓝 (hamiltonian hCE z 1 ψ)) := by
    simpa only [hamiltonian_apply] using
      (hB.add (hF.const_smul (1 : ℂ))).add
        (h0.const_smul (compensation hCE z 1 : ℂ))
  have hc : _root_.IsClosed ((displaced hCE z).graph : Set (Carrier × Carrier)) :=
    (displaced_isSelfAdjoint hCE z).isClosed
  apply hc.mem_of_tendsto (h0.prodMk_nhds hH)
  apply Eventually.of_forall
  intro k
  obtain ⟨a, ha⟩ := hu k
  have he : u k = freeSynthesis hCE a :=
    Subtype.ext (ha.symm.trans (freeSynthesis_coe hCE a).symm)
  rw [he, freeSynthesis_coe]
  rw [← displaced_synthesis hCE z a]
  exact (displaced hCE z).mem_graph
    ⟨synthesis a, fullWeyl_synthesis_mem_freeEnergy hCE z a⟩

theorem displaced_eq_hamiltonian {CE : ℝ} (hCE : 0 ≤ CE) (z : Sector 1) :
    displaced hCE z = hamiltonian hCE z 1 := by
  have hle := hamiltonian_le_displaced hCE z
  have hT := selfAdjoint_formal _ (displaced_isSelfAdjoint hCE z)
  have hHT : (hamiltonian hCE z 1).IsFormalAdjoint (displaced hCE z) := by
    intro u v
    let u' : (displaced hCE z).domain := ⟨(u : Carrier), hle.1 u.property⟩
    have hu : hamiltonian hCE z 1 u = displaced hCE z u' := hle.2 rfl
    rw [hu]
    exact hT u' v
  have hrev := hHT.le_adjoint (hamiltonian_isSelfAdjoint hCE z 1).dense_domain
  rw [LinearPMap.isSelfAdjoint_def.mp (hamiltonian_isSelfAdjoint hCE z 1)] at hrev
  exact le_antisymm hrev hle

theorem conjugate_neg_eq_hamiltonian {CE : ℝ} (hCE : 0 ≤ CE) (z : Sector 1) :
    conjugate (fullWeyl (-z)) (freeEnergy hCE) = hamiltonian hCE z 1 := by
  have hw : fullWeyl (-z) = (fullWeyl z).symm := by
    apply LinearIsometryEquiv.ext
    intro ψ
    exact (fullWeyl_symm_apply z ψ).symm
  rw [hw]
  exact displaced_eq_hamiltonian hCE z

theorem fullWeyl_mem_freeEnergy_iff {CE : ℝ} (hCE : 0 ≤ CE)
    (z : Sector 1) (ψ : Carrier) :
    fullWeyl z ψ ∈ (freeEnergy hCE).domain ↔ ψ ∈ (freeEnergy hCE).domain := by
  rw [← displaced_mem_domain hCE z ψ, displaced_eq_hamiltonian]
  rfl

theorem hamiltonian_eq_weyl_freeEnergy {CE : ℝ} (hCE : 0 ≤ CE)
    (z : Sector 1) (ψ : (freeEnergy hCE).domain) :
    hamiltonian hCE z 1 ψ = (fullWeyl z).symm
      (freeEnergy hCE ⟨fullWeyl z (ψ : Carrier),
        (fullWeyl_mem_freeEnergy_iff hCE z ψ).mpr ψ.property⟩) := by
  let u : (displaced hCE z).domain :=
    ⟨(ψ : Carrier), (fullWeyl_mem_freeEnergy_iff hCE z ψ).mpr ψ.property⟩
  have he : displaced hCE z u = hamiltonian hCE z 1 ψ :=
    (show displaced hCE z ≤ hamiltonian hCE z 1 from
      le_of_eq (displaced_eq_hamiltonian hCE z)).2 rfl
  exact he.symm.trans (displaced_apply hCE z u)

def sourceEvolution {CE : ℝ} (hCE : 0 ≤ CE) (z : Sector 1) (t : ℝ) :
    Carrier ≃ₗᵢ[ℂ] Carrier :=
  ((fullWeyl z).trans (fockEvolution hCE t)).trans (fullWeyl z).symm

theorem sourceEvolution_apply {CE : ℝ} (hCE : 0 ≤ CE)
    (z : Sector 1) (t : ℝ) (ψ : Carrier) :
    sourceEvolution hCE z t ψ = (fullWeyl z).symm
      (fockEvolution hCE t (fullWeyl z ψ)) := rfl

theorem sourceEvolution_norm {CE : ℝ} (hCE : 0 ≤ CE)
    (z : Sector 1) (t : ℝ) (ψ : Carrier) :
    ‖sourceEvolution hCE z t ψ‖ = ‖ψ‖ := (sourceEvolution hCE z t).norm_map ψ

theorem sourceEvolution_zero {CE : ℝ} (hCE : 0 ≤ CE) (z : Sector 1) (ψ : Carrier) :
    sourceEvolution hCE z 0 ψ = ψ := by
  rw [sourceEvolution_apply, fockEvolution_apply, evolve_zero,
    LinearIsometryEquiv.symm_apply_apply]

theorem sourceEvolution_add {CE : ℝ} (hCE : 0 ≤ CE)
    (z : Sector 1) (s t : ℝ) (ψ : Carrier) :
    sourceEvolution hCE z (s + t) ψ =
      sourceEvolution hCE z s (sourceEvolution hCE z t ψ) := by
  simp only [sourceEvolution_apply, LinearIsometryEquiv.apply_symm_apply,
    fockEvolution_apply, evolve_add]

theorem sourceEvolution_neg_left {CE : ℝ} (hCE : 0 ≤ CE)
    (z : Sector 1) (t : ℝ) (ψ : Carrier) :
    sourceEvolution hCE z (-t) (sourceEvolution hCE z t ψ) = ψ := by
  rw [← sourceEvolution_add, neg_add_cancel, sourceEvolution_zero]

theorem sourceEvolution_continuous {CE : ℝ} (hCE : 0 ≤ CE)
    (z : Sector 1) (ψ : Carrier) : Continuous (fun t : ℝ => sourceEvolution hCE z t ψ) :=
  (fullWeyl z).symm.continuous.comp (evolve_continuous hCE (fullWeyl z ψ))

theorem sourceEvolution_mem_domain {CE : ℝ} (hCE : 0 ≤ CE)
    (z : Sector 1) (t : ℝ) (ψ : (freeEnergy hCE).domain) :
    sourceEvolution hCE z t (ψ : Carrier) ∈ (freeEnergy hCE).domain := by
  apply (fullWeyl_mem_freeEnergy_iff hCE z _).mp
  simpa only [sourceEvolution_apply, LinearIsometryEquiv.apply_symm_apply,
    fockEvolution_apply] using evolve_freeEnergy_domain hCE t
      ⟨fullWeyl z (ψ : Carrier), (fullWeyl_mem_freeEnergy_iff hCE z ψ).mpr ψ.property⟩

theorem sourceEvolution_mem_domain_iff {CE : ℝ} (hCE : 0 ≤ CE)
    (z : Sector 1) (t : ℝ) (ψ : Carrier) :
    sourceEvolution hCE z t ψ ∈ (freeEnergy hCE).domain ↔
      ψ ∈ (freeEnergy hCE).domain := by
  constructor
  · intro hψ
    have h := sourceEvolution_mem_domain hCE z (-t)
      ⟨sourceEvolution hCE z t ψ, hψ⟩
    simpa only [sourceEvolution_neg_left] using h
  · intro hψ
    exact sourceEvolution_mem_domain hCE z t ⟨ψ, hψ⟩

theorem sourceEvolution_hamiltonian {CE : ℝ} (hCE : 0 ≤ CE)
    (z : Sector 1) (t : ℝ) (ψ : (freeEnergy hCE).domain) :
    sourceEvolution hCE z t (hamiltonian hCE z 1 ψ) =
      hamiltonian hCE z 1
        ⟨sourceEvolution hCE z t (ψ : Carrier), sourceEvolution_mem_domain hCE z t ψ⟩ := by
  simp only [hamiltonian_eq_weyl_freeEnergy, sourceEvolution_apply,
    LinearIsometryEquiv.apply_symm_apply, fockEvolution_apply]
  exact congrArg (fullWeyl z).symm (evolve_freeEnergy hCE t
    ⟨fullWeyl z (ψ : Carrier), (fullWeyl_mem_freeEnergy_iff hCE z ψ).mpr ψ.property⟩)

end RecognitionPhysics.Derivation.Foundation.NativePhotonWeylSourceConjugacy
end
