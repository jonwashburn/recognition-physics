import RecognitionPhysics.Derivation.Foundation.NativePhotonMassiveField
import RecognitionPhysics.Derivation.Foundation.NativePhotonWeylSourceConjugacy
import RecognitionPhysics.Derivation.Foundation.NativePhotonWeylNumberGraphCore

set_option autoImplicit false

set_option stderrAsMessages false
set_option maxHeartbeats 1000000
noncomputable section
namespace RecognitionPhysics.Derivation.Foundation.NativePhotonMassiveWeylConjugacy

open NativePhotonPhysicalField NativePhotonNumberOperator
open NativePhotonUnitaryOperator NativePhotonWeylNumberGraphCore
open NativePhotonFieldRelativeBound NativePhotonSourceHamiltonian NativePhotonWeightedInsertion
open RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativePhotonFiniteWeyl
open RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativePhotonExponentialTotality
open scoped InnerProductSpace

local instance : NormedSpace ℂ Carrier := inferInstance

variable {CE : ℝ} (hCE : 0 ≤ CE) (nu : ℝ) (z : Sector 1)

def displaced : Carrier →ₗ.[ℂ] Carrier :=
  conjugate (fullWeyl z).symm (NativePhotonMassiveField.operator hCE nu)

theorem fullWeyl_mem_operator_iff (hnu : 0 < nu) (ψ : Carrier) :
    fullWeyl z ψ ∈ (NativePhotonMassiveField.operator hCE nu).domain ↔
      ψ ∈ (NativePhotonMassiveField.operator hCE nu).domain := by
  rw [NativePhotonMassiveField.operator_domain_eq_number hCE nu hnu]
  exact fullWeyl_mem_numberOperator_iff z ψ

theorem displaced_domain_eq_number (hnu : 0 < nu) :
    (displaced hCE nu z).domain = numberOperator.domain := by
  ext ψ
  change fullWeyl z ψ ∈ (NativePhotonMassiveField.operator hCE nu).domain ↔ _
  rw [NativePhotonMassiveField.operator_domain_eq_number hCE nu hnu]
  exact fullWeyl_mem_numberOperator_iff z ψ

theorem displaced_isSelfAdjoint :
    IsSelfAdjoint (displaced hCE nu z) :=
  conjugate_isSelfAdjoint _ _ (NativePhotonMassiveField.operator_isSelfAdjoint hCE nu)

theorem number_domain_le_displaced :
    numberOperator.domain ≤ (displaced hCE nu z).domain := by
  intro ψ hψ
  change fullWeyl z ψ ∈ (NativePhotonMassiveField.operator hCE nu).domain
  exact NativePhotonMassiveField.number_domain_le hCE nu
    (fullWeyl_mem_numberOperator z ⟨ψ, hψ⟩)

theorem sourceFieldOnFree_eq_fieldOnNumber (ψ : numberOperator.domain) :
    sourceFieldOnFree hCE z
        ⟨(ψ : Carrier), numberOperator_domain_le_freeEnergy_domain hCE ψ.property⟩ =
      fieldOnNumber (energy hCE 1 z) ψ := rfl

theorem displaced_number_action (ψ : numberOperator.domain) :
    displaced hCE nu z
        ⟨(ψ : Carrier), number_domain_le_displaced hCE nu z ψ.property⟩ =
      hamiltonian hCE z 1
        ⟨(ψ : Carrier), numberOperator_domain_le_freeEnergy_domain hCE ψ.property⟩ +
      (nu : ℂ) • shiftedNumber z ψ := by
  let W := fullWeyl z
  let w : numberOperator.domain :=
    ⟨W (ψ : Carrier), fullWeyl_mem_numberOperator z ψ⟩
  let f : (freeEnergy hCE).domain :=
    ⟨W (ψ : Carrier), numberOperator_domain_le_freeEnergy_domain hCE w.property⟩
  have hm := congrArg W.symm (NativePhotonMassiveField.operator_action hCE nu w)
  have ha : W.symm (freeEnergy hCE f + (nu : ℂ) • numberOperator w) =
      W.symm (freeEnergy hCE f) + (nu : ℂ) • W.symm (numberOperator w) := by
    simp only [map_add, map_smul]
  have he : W.symm (freeEnergy hCE f) =
      hamiltonian hCE z 1
        ⟨(ψ : Carrier), numberOperator_domain_le_freeEnergy_domain hCE ψ.property⟩ :=
    (NativePhotonWeylSourceConjugacy.hamiltonian_eq_weyl_freeEnergy hCE z
      ⟨(ψ : Carrier), numberOperator_domain_le_freeEnergy_domain hCE ψ.property⟩).symm
  have hn : W.symm (numberOperator w) = shiftedNumber z ψ :=
    (congrArg W.symm (numberOperator_fullWeyl z ψ)).trans
      (W.symm_apply_apply (shiftedNumber z ψ))
  exact hm.trans (ha.trans
    (congrArg₂ (fun a b : Carrier => a + (nu : ℂ) • b) he hn))

theorem displaced_action (ψ : numberOperator.domain) :
    displaced hCE nu z
        ⟨(ψ : Carrier), number_domain_le_displaced hCE nu z ψ.property⟩ =
      freeEnergy hCE
          ⟨(ψ : Carrier), numberOperator_domain_le_freeEnergy_domain hCE ψ.property⟩ +
        (nu : ℂ) • numberOperator ψ +
        fieldOnNumber (energy hCE 1 z) ψ +
        (nu : ℂ) • fieldOnNumber z ψ +
        ((‖sqrtOnePhoton hCE z‖ ^ 2 + nu * ‖z‖ ^ 2 : ℝ) : ℂ) •
          (ψ : Carrier) := by
  rw [displaced_number_action, hamiltonian_apply,
    sourceFieldOnFree_eq_fieldOnNumber]
  simp only [Complex.ofReal_one, one_smul, compensation, one_pow, one_mul,
    shiftedNumber, smul_add, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.ofReal_pow, add_smul, smul_smul]
  abel

theorem operator_fullWeyl (ψ : numberOperator.domain) :
    NativePhotonMassiveField.operator hCE nu
        ⟨fullWeyl z (ψ : Carrier),
          NativePhotonMassiveField.number_domain_le hCE nu
            (fullWeyl_mem_numberOperator z ψ)⟩ =
      fullWeyl z
        (freeEnergy hCE
            ⟨(ψ : Carrier), numberOperator_domain_le_freeEnergy_domain hCE ψ.property⟩ +
          (nu : ℂ) • numberOperator ψ +
          fieldOnNumber (energy hCE 1 z) ψ +
          (nu : ℂ) • fieldOnNumber z ψ +
          ((‖sqrtOnePhoton hCE z‖ ^ 2 + nu * ‖z‖ ^ 2 : ℝ) : ℂ) •
            (ψ : Carrier)) := by
  have h := congrArg (fullWeyl z) (displaced_action hCE nu z ψ)
  change fullWeyl z ((fullWeyl z).symm
    (NativePhotonMassiveField.operator hCE nu
      ⟨fullWeyl z (ψ : Carrier),
        NativePhotonMassiveField.number_domain_le hCE nu
          (fullWeyl_mem_numberOperator z ψ)⟩)) = _ at h
  simpa only [LinearIsometryEquiv.apply_symm_apply] using h

end RecognitionPhysics.Derivation.Foundation.NativePhotonMassiveWeylConjugacy
