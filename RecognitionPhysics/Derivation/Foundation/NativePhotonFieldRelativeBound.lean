import RecognitionPhysics.Derivation.Foundation.NativePhotonFockEnergyBounds

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonFieldRelativeBound

open NativePhotonPhysicalField NativePhotonCreation NativePhotonFockOperators
open NativePhotonWeightedInsertion NativePhotonAnnihilationEnergy
open NativePhotonFockEnergyBounds
open LinearPMap
open scoped InnerProductSpace

noncomputable section

theorem energyMoment_le_norm_product {CE : ℝ} (hCE : 0 ≤ CE)
    (ψ : (freeEnergy hCE).domain) :
    energyMoment hCE (ψ : Carrier) ≤
      ‖(ψ : Carrier)‖ * ‖freeEnergy hCE ψ‖ := by
  rw [energyMoment_eq_inner]
  exact re_inner_le_norm (𝕜 := ℂ) (ψ : Carrier) (freeEnergy hCE ψ)

theorem two_mul_sqrt_le (E p b s ε : ℝ)
    (hE0 : 0 ≤ E) (hp : 0 ≤ p) (hb : 0 ≤ b)
    (hε : 0 < ε) (hE : E ≤ p * b) :
    2 * (s * Real.sqrt E) ≤ ε * b + (s ^ 2 / ε) * p := by
  have hproduct :
      s ^ 2 * (p * b) = (ε * b) * ((s ^ 2 / ε) * p) := by
    field_simp [ne_of_gt hε] <;> ring
  have hsq :
      (-(s * Real.sqrt E)) ^ 2 ≤
        (ε * b) * ((s ^ 2 / ε) * p) := by
    calc
      (-(s * Real.sqrt E)) ^ 2 = s ^ 2 * E := by
        rw [neg_sq, mul_pow, Real.sq_sqrt hE0]
      _ ≤ s ^ 2 * (p * b) :=
        mul_le_mul_of_nonneg_left hE (sq_nonneg s)
      _ = (ε * b) * ((s ^ 2 / ε) * p) := hproduct
  have h :=
    NativePhotonSourceForm.compensated_nonneg_of_sq_le
      (mul_nonneg hε.le hb)
      (mul_nonneg (div_nonneg (sq_nonneg s) hε.le) hp)
      hsq
  linarith

theorem sourceFieldValue_infinitesimal_bound {CE : ℝ} (hCE : 0 ≤ CE)
    (z : Sector 1) (ψ : (freeEnergy hCE).domain)
    (ε : ℝ) (hε : 0 < ε) :
    ‖sourceFieldValue hCE z (ψ : Carrier)
      (freeEnergy_hasFiniteEnergy hCE ψ)‖ ≤
      ε * ‖freeEnergy hCE ψ‖ +
        (‖energy hCE 1 z‖ + ‖sqrtOnePhoton hCE z‖ ^ 2 / ε) *
          ‖(ψ : Carrier)‖ := by
  have hy := two_mul_sqrt_le
    (energyMoment hCE (ψ : Carrier))
    ‖(ψ : Carrier)‖ ‖freeEnergy hCE ψ‖ ‖sqrtOnePhoton hCE z‖ ε
    (energyMoment_nonneg hCE (ψ : Carrier))
    (norm_nonneg _) (norm_nonneg _) hε
    (energyMoment_le_norm_product hCE ψ)
  calc
    ‖sourceFieldValue hCE z (ψ : Carrier)
        (freeEnergy_hasFiniteEnergy hCE ψ)‖ ≤
        ‖energy hCE 1 z‖ * ‖(ψ : Carrier)‖ +
          2 * (‖sqrtOnePhoton hCE z‖ *
            Real.sqrt (energyMoment hCE (ψ : Carrier))) :=
      sourceFieldValue_norm_le hCE z (ψ : Carrier)
        (freeEnergy_hasFiniteEnergy hCE ψ)
    _ ≤ ‖energy hCE 1 z‖ * ‖(ψ : Carrier)‖ +
        (ε * ‖freeEnergy hCE ψ‖ +
          (‖sqrtOnePhoton hCE z‖ ^ 2 / ε) * ‖(ψ : Carrier)‖) := by
      linarith
    _ = ε * ‖freeEnergy hCE ψ‖ +
        (‖energy hCE 1 z‖ + ‖sqrtOnePhoton hCE z‖ ^ 2 / ε) *
          ‖(ψ : Carrier)‖ := by ring

theorem freeEnergy_domain_le_source_creation {CE : ℝ}
    (hCE : 0 ≤ CE) (z : Sector 1) :
    (freeEnergy hCE).domain ≤ (creation (energy hCE 1 z)).domain := by
  intro ψ hψ
  exact finiteEnergy_mem_source_creation hCE z ψ
    (freeEnergy_hasFiniteEnergy hCE ⟨ψ, hψ⟩)

theorem freeEnergy_domain_le_source_annihilation {CE : ℝ}
    (hCE : 0 ≤ CE) (z : Sector 1) :
    (freeEnergy hCE).domain ≤ (annihilation (energy hCE 1 z)).domain := by
  intro ψ hψ
  exact finiteEnergy_mem_source_annihilation hCE z ψ
    (freeEnergy_hasFiniteEnergy hCE ⟨ψ, hψ⟩)

def sourceCreationOnFree {CE : ℝ} (hCE : 0 ≤ CE) (z : Sector 1) :
    (freeEnergy hCE).domain →ₗ[ℂ] Carrier :=
  (creation (energy hCE 1 z)).toFun.comp
    (Submodule.inclusion (freeEnergy_domain_le_source_creation hCE z))

def sourceAnnihilationOnFree {CE : ℝ} (hCE : 0 ≤ CE) (z : Sector 1) :
    (freeEnergy hCE).domain →ₗ[ℂ] Carrier :=
  (annihilation (energy hCE 1 z)).toFun.comp
    (Submodule.inclusion (freeEnergy_domain_le_source_annihilation hCE z))

def sourceFieldOnFree {CE : ℝ} (hCE : 0 ≤ CE) (z : Sector 1) :
    (freeEnergy hCE).domain →ₗ[ℂ] Carrier :=
  sourceCreationOnFree hCE z + sourceAnnihilationOnFree hCE z

theorem sourceFieldOnFree_apply {CE : ℝ} (hCE : 0 ≤ CE)
    (z : Sector 1) (ψ : (freeEnergy hCE).domain) :
    sourceFieldOnFree hCE z ψ =
      sourceFieldValue hCE z (ψ : Carrier)
        (freeEnergy_hasFiniteEnergy hCE ψ) := rfl

def sourceField {CE : ℝ} (hCE : 0 ≤ CE) (z : Sector 1) :
    Carrier →ₗ.[ℂ] Carrier :=
  ⟨(freeEnergy hCE).domain, sourceFieldOnFree hCE z⟩

theorem sourceField_domain {CE : ℝ} (hCE : 0 ≤ CE) (z : Sector 1) :
    (sourceField hCE z).domain = (freeEnergy hCE).domain := rfl

theorem sourceField_apply {CE : ℝ} (hCE : 0 ≤ CE)
    (z : Sector 1) (ψ : (freeEnergy hCE).domain) :
    sourceField hCE z ψ =
      sourceFieldValue hCE z (ψ : Carrier)
        (freeEnergy_hasFiniteEnergy hCE ψ) := rfl

theorem sourceField_denseDomain {CE : ℝ} (hCE : 0 ≤ CE) (z : Sector 1) :
    Dense ((sourceField hCE z).domain : Set Carrier) :=
  freeEnergy_denseDomain hCE

theorem sourceFieldOnFree_symmetric {CE : ℝ} (hCE : 0 ≤ CE)
    (z : Sector 1) (ψ φ : (freeEnergy hCE).domain) :
    inner ℂ (sourceFieldOnFree hCE z ψ) (φ : Carrier) =
      inner ℂ (ψ : Carrier) (sourceFieldOnFree hCE z φ) := by
  have h :=
    NativePhotonFockShift.raising_isFormalAdjoint_lowering
      (fun n => createSector n (energy hCE 1 z))
  have hc := h
    (Submodule.inclusion (freeEnergy_domain_le_source_creation hCE z) ψ)
    (Submodule.inclusion (freeEnergy_domain_le_source_annihilation hCE z) φ)
  have ha := h.symm
    (Submodule.inclusion (freeEnergy_domain_le_source_annihilation hCE z) ψ)
    (Submodule.inclusion (freeEnergy_domain_le_source_creation hCE z) φ)
  change inner ℂ (sourceCreationOnFree hCE z ψ) (φ : Carrier) =
    inner ℂ (ψ : Carrier) (sourceAnnihilationOnFree hCE z φ) at hc
  change inner ℂ (sourceAnnihilationOnFree hCE z ψ) (φ : Carrier) =
    inner ℂ (ψ : Carrier) (sourceCreationOnFree hCE z φ) at ha
  change inner ℂ
      (sourceCreationOnFree hCE z ψ + sourceAnnihilationOnFree hCE z ψ)
      (φ : Carrier) =
    inner ℂ (ψ : Carrier)
      (sourceCreationOnFree hCE z φ + sourceAnnihilationOnFree hCE z φ)
  rw [inner_add_left, inner_add_right, hc, ha, add_comm]

theorem sourceField_isFormalAdjoint {CE : ℝ} (hCE : 0 ≤ CE)
    (z : Sector 1) :
    (sourceField hCE z).IsFormalAdjoint (sourceField hCE z) := by
  intro ψ φ
  exact sourceFieldOnFree_symmetric hCE z ψ φ

theorem sourceField_le_adjoint {CE : ℝ} (hCE : 0 ≤ CE)
    (z : Sector 1) :
    sourceField hCE z ≤ (sourceField hCE z)† :=
  (sourceField_isFormalAdjoint hCE z).le_adjoint
    (sourceField_denseDomain hCE z)

theorem sourceField_norm_le {CE : ℝ} (hCE : 0 ≤ CE)
    (z : Sector 1) (ψ : (freeEnergy hCE).domain)
    (ε : ℝ) (hε : 0 < ε) :
    ‖sourceField hCE z ψ‖ ≤ ε * ‖freeEnergy hCE ψ‖ +
      (‖energy hCE 1 z‖ + ‖sqrtOnePhoton hCE z‖ ^ 2 / ε) *
        ‖(ψ : Carrier)‖ := by
  rw [sourceField_apply]
  exact sourceFieldValue_infinitesimal_bound hCE z ψ ε hε

theorem sourceField_infinitesimally_bounded {CE : ℝ}
    (hCE : 0 ≤ CE) (z : Sector 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ ψ : (freeEnergy hCE).domain,
        ‖sourceField hCE z ψ‖ ≤
          ε * ‖freeEnergy hCE ψ‖ + C * ‖(ψ : Carrier)‖ := by
  refine ⟨‖energy hCE 1 z‖ + ‖sqrtOnePhoton hCE z‖ ^ 2 / ε, ?_, ?_⟩
  · exact add_nonneg (norm_nonneg _)
      (div_nonneg (sq_nonneg _) hε.le)
  · intro ψ
    exact sourceField_norm_le hCE z ψ ε hε

end
end RecognitionPhysics.Derivation.Foundation.NativePhotonFieldRelativeBound
