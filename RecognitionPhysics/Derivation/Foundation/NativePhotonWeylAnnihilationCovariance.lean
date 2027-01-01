import RecognitionPhysics.Derivation.Foundation.NativePhotonWeylEnergyOverlap
import RecognitionPhysics.Derivation.Foundation.NativePhotonWeylNumberGraphCore

noncomputable section
namespace RecognitionPhysics.Derivation.Foundation.NativePhotonWeylAnnihilationCovariance

open Filter NativePhotonPhysicalField NativePhotonFockOperators
open NativePhotonNumberOperator NativePhotonWeylNumberGraphCore
open NativePhotonExponentialVector NativePhotonExponentialEigenvector
open NativePhotonFiniteSpanEnergy NativePhotonGraphCore
open RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativePhotonFiniteWeyl
open RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativePhotonExponentialTotality
open scoped InnerProductSpace Topology
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 50000
set_option maxRecDepth 4096

local instance (n : ℕ) : NormedSpace ℂ (Sector n) := inferInstance
local instance : NormedSpace ℂ Carrier := inferInstance

theorem annihilation_fullWeyl_exponential (h z g : Sector 1) :
    annihilationOnNumber h
        ⟨fullWeyl z (exponentialVector g),
          fullWeyl_exponentialVector_mem_numberOperator z g⟩ =
      fullWeyl z
        (annihilationOnNumber h
            ⟨exponentialVector g, exponentialVector_mem_numberOperator g⟩ +
          inner ℂ h z • exponentialVector g) := by
  have he :
      (⟨fullWeyl z (exponentialVector g),
          fullWeyl_exponentialVector_mem_numberOperator z g⟩ :
        numberOperator.domain) =
      amplitude z g •
        (⟨exponentialVector (g + z), exponentialVector_mem_numberOperator (g + z)⟩ :
          numberOperator.domain) :=
    Subtype.ext (fullWeyl_generator z g)
  have ha (f : Sector 1) :
      annihilationOnNumber h
          ⟨exponentialVector f, exponentialVector_mem_numberOperator f⟩ =
        inner ℂ h f • exponentialVector f :=
    annihilation_exponentialVector f h
  rw [he, map_smul, ha, ha, inner_add_right]
  simp only [map_add, map_smul, fullWeyl_generator, smul_smul, ← add_smul]
  congr 1
  ring

theorem annihilation_fullWeyl_synthesis (h z : Sector 1) (a : Coefficients) :
    annihilationOnNumber h (weylNumberSynthesis z a) =
      fullWeyl z (annihilationOnNumber h (numberSynthesis a) +
        inner ℂ h z • synthesis a) := by
  have he :
      (annihilationOnNumber h).comp (weylNumberSynthesis z) =
        (fullWeyl z).toLinearMap.comp
          ((annihilationOnNumber h).comp numberSynthesis +
            (inner ℂ h z) • synthesis) := by
    apply Finsupp.lhom_ext
    intro g c
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
      weylNumberSynthesis, numberSynthesis, domainSynthesis, synthesis,
      Finsupp.linearCombination_single, map_smul]
    rw [smul_comm (inner ℂ h z) c (exponentialVector g), ← smul_add, map_smul]
    exact congrArg (fun v : Carrier => c • v)
      (annihilation_fullWeyl_exponential h z g)
  exact LinearMap.congr_fun he a

theorem annihilation_fullWeyl_number (h z : Sector 1)
    (φ : numberOperator.domain) :
    annihilation h
        ⟨fullWeyl z (φ : Carrier),
          numberDomain_le_annihilation h (fullWeyl_mem_numberOperator z φ)⟩ =
      fullWeyl z (annihilationOnNumber h φ + inner ℂ h z • (φ : Carrier)) := by
  obtain ⟨u, hu, h0, hN⟩ := exists_exponential_number_graph_sequence φ
  have ha : Tendsto (fun k => annihilationOnNumber h (u k)) atTop
      (𝓝 (annihilationOnNumber h φ)) := by
    apply relative_value_tendsto numberOperator (annihilationOnNumber h) ‖h‖ ‖h‖
      (fun v => ?_) u φ h0 hN
    simpa only [mul_add] using annihilationOnNumber_norm_le h v
  have hw := ((fullWeyl z).continuous.tendsto (φ : Carrier)).comp h0
  have hr := ((fullWeyl z).continuous.tendsto
    (annihilationOnNumber h φ + inner ℂ h z • (φ : Carrier))).comp
      (ha.add (h0.const_smul (inner ℂ h z)))
  have hc : _root_.IsClosed
      ((annihilation h).graph : Set (Carrier × Carrier)) :=
    NativePhotonFockShift.lowering_isClosed
      (fun n => NativePhotonCreation.createSector n h)
  have hm :
      (fullWeyl z (φ : Carrier),
        fullWeyl z (annihilationOnNumber h φ + inner ℂ h z • (φ : Carrier))) ∈
      (annihilation h).graph := by
    apply hc.mem_of_tendsto (hw.prodMk_nhds hr)
    apply Eventually.of_forall
    intro k
    change (fullWeyl z (u k : Carrier),
      fullWeyl z (annihilationOnNumber h (u k) + inner ℂ h z • (u k : Carrier))) ∈
      (annihilation h).graph
    obtain ⟨a, hcoeff⟩ := hu k
    have he : u k = numberSynthesis a :=
      Subtype.ext (hcoeff.symm.trans (numberSynthesis_coe a).symm)
    rw [he, numberSynthesis_coe]
    rw [← weylNumberSynthesis_coe z a,
      ← annihilation_fullWeyl_synthesis h z a]
    exact (annihilation h).mem_graph
      ⟨(weylNumberSynthesis z a : Carrier),
        numberDomain_le_annihilation h (weylNumberSynthesis z a).property⟩
  obtain ⟨v, hv⟩ := (LinearPMap.mem_graph_iff' (annihilation h)).mp hm
  have he : v =
      ⟨fullWeyl z (φ : Carrier),
        numberDomain_le_annihilation h (fullWeyl_mem_numberOperator z φ)⟩ :=
    Subtype.ext (congrArg Prod.fst hv)
  have hv' := congrArg Prod.snd hv
  rw [he] at hv'
  exact hv'

end RecognitionPhysics.Derivation.Foundation.NativePhotonWeylAnnihilationCovariance

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonWeylAnnihilationCovariance

open Filter RecognitionPhysics.Derivation.Foundation
open NativePhotonPhysicalField NativePhotonCreation NativePhotonFockOperators
open NativePhotonNumberOperator NativePhotonExponentialEigenvector
open NativePhotonExponentialVector NativePhotonWeylEnergyOverlap
open NativePhotonWeylGenerator
open NativePhotonWeylNumberGraphCore NativePhotonNeumannPerturbation NativePhotonGraphCore
open RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativePhotonFiniteWeyl
open RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativePhotonExponentialTotality
open scoped BigOperators Topology InnerProductSpace

set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 200000
local instance (n : ℕ) : NormedSpace ℂ (Sector n) := inferInstance
local instance : NormedSpace ℂ Carrier := inferInstance

theorem annihilation_weyl_on_exponentialSpan (h z : Sector 1)
    (φ : numberOperator.domain) (hφ : (φ : Carrier) ∈ exponentialSpan) :
    annihilationOnNumber h ⟨fullWeyl z φ, fullWeyl_mem_numberOperator z φ⟩ =
      fullWeyl z (annihilationOnNumber h φ + inner ℂ h z • (φ : Carrier)) := by
  apply ext_inner_left ℂ
  have he : (fun x : Carrier => inner ℂ x
        (annihilationOnNumber h ⟨fullWeyl z φ, fullWeyl_mem_numberOperator z φ⟩)) =
      (fun x : Carrier => inner ℂ x
        (fullWeyl z (annihilationOnNumber h φ + inner ℂ h z • (φ : Carrier)))) := by
    apply exponentialSpan_subtype_dense.equalizer
      (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)
    funext x
    change inner ℂ (x : Carrier)
      (annihilationOnNumber h ⟨fullWeyl z φ, fullWeyl_mem_numberOperator z φ⟩) =
      inner ℂ (x : Carrier)
        (fullWeyl z (annihilationOnNumber h φ + inner ℂ h z • (φ : Carrier)))
    have hk := exponentialSpan_weak_commutator h z x ⟨(φ : Carrier), hφ⟩
    have ha := NativePhotonFockShift.raising_isFormalAdjoint_lowering
      (fun n => createSector n h)
      (Submodule.inclusion (exponentialSpan_le_creation h) x)
      (Submodule.inclusion (numberDomain_le_annihilation h)
        (⟨fullWeyl z φ, fullWeyl_mem_numberOperator z φ⟩ : numberOperator.domain))
    change inner ℂ (spanCreation h x) (fullWeyl z φ) =
      inner ℂ (x : Carrier)
        (annihilationOnNumber h ⟨fullWeyl z φ, fullWeyl_mem_numberOperator z φ⟩) at ha
    change inner ℂ (spanCreation h x) (fullWeyl z φ) -
      inner ℂ (x : Carrier) (fullWeyl z (annihilationOnNumber h φ)) = _ at hk
    simp only [map_add, map_smul, inner_add_right, inner_smul_right]
    rw [← ha]
    have hk' : inner ℂ (spanCreation h x) (fullWeyl z φ) =
        (inner ℂ h z * inner ℂ (x : Carrier) (fullWeyl z φ)) +
          inner ℂ (x : Carrier) (fullWeyl z (annihilationOnNumber h φ)) := by
      apply sub_eq_iff_eq_add.mp
      exact hk
    exact hk'.trans (add_comm _ _)
  exact fun x => congrFun he x

private theorem annihilation_number_graph_tendsto (h : Sector 1)
    (u : ℕ → numberOperator.domain) (φ : numberOperator.domain)
    (h0 : Tendsto (fun k => (u k : Carrier)) atTop (𝓝 (φ : Carrier)))
    (hN : Tendsto (fun k => numberOperator (u k)) atTop (𝓝 (numberOperator φ))) :
    Tendsto (fun k => annihilationOnNumber h (u k)) atTop
      (𝓝 (annihilationOnNumber h φ)) := by
  have hbound (v : numberOperator.domain) :
      ‖annihilationOnNumber h v‖ ≤
        ‖h‖ * ‖numberOperator v‖ + ‖h‖ * ‖(v : Carrier)‖ := by
    rw [← mul_add]
    exact annihilationOnNumber_norm_le h v
  exact relative_value_tendsto numberOperator (annihilationOnNumber h)
    ‖h‖ ‖h‖ hbound u φ h0 hN

private theorem weyl_annihilation_graph_limit (h z : Sector 1)
    (φ : numberOperator.domain) (u : ℕ → numberOperator.domain)
    (hu : ∀ k, (u k : Carrier) ∈ exponentialSpan)
    (h0 : Tendsto (fun k => (u k : Carrier)) atTop (𝓝 (φ : Carrier)))
    (hN : Tendsto (fun k => numberOperator (u k)) atTop (𝓝 (numberOperator φ))) :
    (fullWeyl z φ, fullWeyl z
      (annihilationOnNumber h φ + inner ℂ h z • (φ : Carrier))) ∈
        (annihilation h).graph := by
  have hA := annihilation_number_graph_tendsto h u φ h0 hN
  have hfirst : Tendsto (fun k => fullWeyl z (u k)) atTop
      (𝓝 (fullWeyl z φ)) :=
    ((fullWeyl z).continuous.tendsto φ).comp h0
  have hsecond : Tendsto
      (fun k => fullWeyl z (annihilationOnNumber h (u k) +
        inner ℂ h z • (u k : Carrier))) atTop
      (𝓝 (fullWeyl z (annihilationOnNumber h φ + inner ℂ h z • (φ : Carrier)))) :=
    ((fullWeyl z).continuous.tendsto
      (annihilationOnNumber h φ + inner ℂ h z • (φ : Carrier))).comp
        (hA.add (h0.const_smul (inner ℂ h z)))
  have hc : _root_.IsClosed ((annihilation h).graph : Set (Carrier × Carrier)) :=
    annihilation_isClosed h
  apply hc.mem_of_tendsto (hfirst.prodMk_nhds hsecond)
  apply Eventually.of_forall
  intro k
  rw [← annihilation_weyl_on_exponentialSpan h z (u k) (hu k)]
  exact (annihilation h).mem_graph
    ⟨fullWeyl z (u k), numberDomain_le_annihilation h
      (fullWeyl_mem_numberOperator z (u k))⟩

theorem annihilation_weyl_on_number (h z : Sector 1)
    (φ : numberOperator.domain) :
    annihilationOnNumber h ⟨fullWeyl z φ, fullWeyl_mem_numberOperator z φ⟩ =
      fullWeyl z (annihilationOnNumber h φ + inner ℂ h z • (φ : Carrier)) := by
  obtain ⟨u, hu, h0, hN⟩ := exists_exponential_number_graph_sequence φ
  have hg := weyl_annihilation_graph_limit h z φ u hu h0 hN
  obtain ⟨v, hv⟩ := (LinearPMap.mem_graph_iff' (annihilation h)).mp hg
  have hv' : (v : Carrier) = fullWeyl z φ := congrArg Prod.fst hv
  have hv'' : annihilation h v =
      fullWeyl z (annihilationOnNumber h φ + inner ℂ h z • (φ : Carrier)) := congrArg Prod.snd hv
  have he : (⟨fullWeyl z φ, numberDomain_le_annihilation h
      (fullWeyl_mem_numberOperator z φ)⟩ : (annihilation h).domain) = v :=
    Subtype.ext hv'.symm
  change annihilation h ⟨fullWeyl z φ, numberDomain_le_annihilation h
    (fullWeyl_mem_numberOperator z φ)⟩ = _
  rw [he]
  exact hv''

end RecognitionPhysics.Derivation.Foundation.NativePhotonWeylAnnihilationCovariance
