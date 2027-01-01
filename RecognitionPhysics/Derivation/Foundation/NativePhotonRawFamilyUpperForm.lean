import RecognitionPhysics.Derivation.Foundation.NativePhotonRawFamilyFormBounds

noncomputable section
namespace RecognitionPhysics.Derivation.Foundation.NativePhotonRawFamilyUpperForm

open NativePhotonPhysicalField NativePhotonWeightedInsertion
open NativePhotonRawFamily NativePhotonRawOnFree NativePhotonGaussianEmbedding
open NativePhotonGaussianRawImage NativePhotonWeightedFieldHamiltonian
open NativePhotonAnnihilationEnergy NativePhotonFockEnergyBounds
open NativePhotonFieldRelativeBound NativePhotonRawFamilyFormBounds
open RecognitionPhysics.Cost.RawContactTail
open scoped InnerProductSpace BigOperators

set_option autoImplicit false

variable {CE : ℝ} (hCE : 0 ≤ CE)

theorem raw_norm_le_field (h : Sector 1) (ell : ℝ)
    (ψ : (freeEnergy hCE).domain) :
    ‖raw hCE h ell ψ‖ ≤ ‖fieldOnFree hCE h ψ‖ +
      rawF ell * ‖(ψ : Carrier)‖ := by
  by_cases hg : sqrtOnePhoton hCE h = 0
  · rw [raw_of_zero hCE h ell hg]
    simp only [LinearMap.smul_apply, Submodule.subtype_apply, norm_smul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (rawF_nonneg ell)]
    linarith [norm_nonneg (fieldOnFree hCE h ψ)]
  · rw [raw_of_ne_zero hCE h ell hg,
      ← (sourceEmbedding (sqrtOnePhoton hCE h) hg).norm_map]
    change ‖sourceEmbedding _ hg (nativeRawValue hCE h hg ell ψ)‖ ≤ _
    rw [embedding_nativeRawValue]
    exact physicalRaw_norm_le hCE h hg ell ψ

def remainder (h : Sector 1) (ell eta : ℝ) : ℝ :=
  ‖sqrtOnePhoton hCE h‖ + rawF ell + ‖h‖ ^ 2 / eta

theorem raw_upper_form (h : Sector 1) (ell eta : ℝ) (heta : 0 < eta)
    (ψ : (freeEnergy hCE).domain) :
    (inner ℂ (ψ : Carrier) (raw hCE h ell ψ)).re ≤
      eta * (inner ℂ (ψ : Carrier) (freeEnergy hCE ψ)).re +
        remainder hCE h ell eta * ‖(ψ : Carrier)‖ ^ 2 := by
  have hraw := raw_norm_le_field hCE h ell ψ
  have hf := fieldValue_norm_le hCE h (ψ : Carrier)
    (freeEnergy_hasFiniteEnergy hCE ψ)
  rw [← fieldOnFree_apply, energyMoment_eq_inner] at hf
  have hr := re_inner_le_norm (𝕜 := ℂ) (ψ : Carrier) (raw hCE h ell ψ)
  simp only [RCLike.re_to_complex] at hr
  have hrmul := mul_le_mul_of_nonneg_left hraw (norm_nonneg (ψ : Carrier))
  have hfmul := mul_le_mul_of_nonneg_left hf (norm_nonneg (ψ : Carrier))
  have hy := two_mul_sqrt_le (energyMoment hCE (ψ : Carrier)) 1
    (energyMoment hCE (ψ : Carrier)) (‖h‖ * ‖(ψ : Carrier)‖) eta
    (energyMoment_nonneg hCE (ψ : Carrier)) (by norm_num)
    (energyMoment_nonneg hCE (ψ : Carrier)) heta (by simp)
  have hy' : 2 * ‖(ψ : Carrier)‖ * (‖h‖ *
      Real.sqrt (energyMoment hCE (ψ : Carrier))) ≤
      eta * energyMoment hCE (ψ : Carrier) +
        (‖h‖ ^ 2 / eta) * ‖(ψ : Carrier)‖ ^ 2 := by
    convert hy using 1 <;> ring
  rw [energyMoment_eq_inner] at hy'
  unfold remainder
  nlinarith

variable {ι : Type*} [Fintype ι] (h : ι → Sector 1) (ell : ι → ℝ)

def familyRemainder (eta : ℝ) : ℝ := ∑ i, remainder hCE (h i) (ell i) eta

set_option synthInstance.maxHeartbeats 200000 in

theorem raw_upper_form_budget (eta : ℝ) (heta : 0 < eta) :
    RawUpperFormBudget hCE h ell ((Fintype.card ι : ℝ) * eta)
      (familyRemainder hCE h ell eta) := by
  intro ψ
  change (inner ℂ (ψ : Carrier)
    (interaction hCE (fun _ : ι => 1) h ell ψ)).re ≤ _
  rw [interaction_apply, inner_sum, Complex.re_sum]
  simp only [Complex.ofReal_one, one_smul]
  calc
    _ ≤ ∑ i, (eta * (inner ℂ (ψ : Carrier) (freeEnergy hCE ψ)).re +
        remainder hCE (h i) (ell i) eta * ‖(ψ : Carrier)‖ ^ 2) :=
      Finset.sum_le_sum fun i _ => raw_upper_form hCE (h i) (ell i) eta heta ψ
    _ = _ := by
      simp only [familyRemainder, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, Finset.sum_mul]
      ring

theorem raw_upper_form_budget_exists (eta : ℝ) (heta : 0 < eta) :
    ∃ K : ℝ, RawUpperFormBudget hCE h ell eta K := by
  let delta : ℝ := eta / ((Fintype.card ι : ℝ) + 1)
  have hden : 0 < (Fintype.card ι : ℝ) + 1 := by positivity
  have hdelta : 0 < delta := div_pos heta hden
  refine ⟨familyRemainder hCE h ell delta, ?_⟩
  intro ψ
  have hb := raw_upper_form_budget hCE h ell delta hdelta ψ
  have hcoeff : (Fintype.card ι : ℝ) * delta ≤ eta := by
    have heq : ((Fintype.card ι : ℝ) + 1) * delta = eta := by
      dsimp [delta]
      field_simp [ne_of_gt hden] <;> ring
    nlinarith
  exact hb.trans (add_le_add_left
    (mul_le_mul_of_nonneg_right hcoeff (freeEnergy_nonneg hCE ψ)) _)

theorem common_coupling_has_lower_bound (g : ℝ) :
    ∃ baseline : ℝ, ∀ ψ : (freeEnergy hCE).domain,
      baseline * ‖(ψ : Carrier)‖ ^ 2 ≤
        (inner ℂ (ψ : Carrier)
          (NativePhotonRawFamilyHamiltonian.hamiltonian hCE
            (fun _ : ι => g) h ell ψ)).re := by
  by_cases hg : 0 ≤ g
  · refine ⟨0, ?_⟩
    intro ψ
    simpa only [zero_mul] using hamiltonian_nonnegative hCE
      (fun _ : ι => g) h ell (fun _ => hg) ψ
  · have hneg : g < 0 := lt_of_not_ge hg
    let eta : ℝ := -(1 / g)
    have heta : 0 < eta := neg_pos.mpr
      (div_neg_of_pos_of_neg (by norm_num : (0 : ℝ) < 1) hneg)
    have hprod : g * eta = -1 := by
      dsimp [eta]
      field_simp [ne_of_lt hneg] <;> ring
    have hfree : 0 ≤ 1 + g * eta := by rw [hprod]; norm_num
    obtain ⟨K, hK⟩ := raw_upper_form_budget_exists hCE h ell eta heta
    exact ⟨g * K, fun ψ => hamiltonian_lower_bound_of_raw_upper_form
      hCE h ell g eta K hneg.le hfree hK ψ⟩

end RecognitionPhysics.Derivation.Foundation.NativePhotonRawFamilyUpperForm
