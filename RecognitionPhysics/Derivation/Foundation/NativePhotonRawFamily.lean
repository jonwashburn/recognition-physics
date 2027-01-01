import RecognitionPhysics.Derivation.Foundation.NativePhotonRawHamiltonian

noncomputable section

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonRawFamily

open NativePhotonPhysicalField NativePhotonWeightedInsertion
open NativePhotonCreation NativePhotonFockOperators
open NativePhotonWeightedFieldHamiltonian NativePhotonRawOnFree
open RecognitionPhysics.Cost.RawContactTail
open scoped InnerProductSpace BigOperators

local instance (n : ℕ) : NormedSpace ℂ (Sector n) := inferInstance
local instance : NormedSpace ℂ Carrier := inferInstance

variable {CE : ℝ} (hCE : 0 ≤ CE)

set_option synthInstance.maxHeartbeats 200000 in
local instance : SMul ℂ ((freeEnergy hCE).domain →ₗ[ℂ] Carrier) := inferInstance

theorem createSector_zero (n : ℕ) (f : Sector n) : createSector n 0 f = 0 := by
  apply norm_eq_zero.mp
  exact le_antisymm (by simpa using createSector_norm_le n 0 f) (norm_nonneg _)

theorem annihilateSector_zero (n : ℕ) (f : Sector (n + 1)) :
    annihilateSector n 0 f = 0 := by
  apply norm_eq_zero.mp
  exact le_antisymm (by simpa using annihilateSector_norm_le n 0 f) (norm_nonneg _)

theorem fieldOnFree_eq_zero (h : Sector 1) (hg : sqrtOnePhoton hCE h = 0)
    (ψ : (freeEnergy hCE).domain) : fieldOnFree hCE h ψ = 0 := by
  have hc : creationOnFree hCE h ψ = 0 := by
    apply lp.ext
    funext n
    cases n with
    | zero => rfl
    | succ n =>
      change createSector n (sqrtOnePhoton hCE h) ((ψ : Carrier) n) = 0
      rw [hg, createSector_zero]
  have ha : annihilationOnFree hCE h ψ = 0 := by
    apply lp.ext
    funext n
    change annihilateSector n (sqrtOnePhoton hCE h) ((ψ : Carrier) (n + 1)) = 0
    rw [hg, annihilateSector_zero]
  change creationOnFree hCE h ψ + annihilationOnFree hCE h ψ = 0
  rw [hc, ha, add_zero]

def raw (h : Sector 1) (ell : ℝ) : (freeEnergy hCE).domain →ₗ[ℂ] Carrier := by
  classical
  exact if hg : sqrtOnePhoton hCE h = 0 then
    (rawF ell : ℂ) • (freeEnergy hCE).domain.subtype
  else rawOnFree hCE h hg ell

theorem raw_of_zero (h : Sector 1) (ell : ℝ) (hg : sqrtOnePhoton hCE h = 0) :
    raw hCE h ell = (rawF ell : ℂ) • (freeEnergy hCE).domain.subtype := by
  simp only [raw, dif_pos hg]

theorem raw_of_ne_zero (h : Sector 1) (ell : ℝ) (hg : sqrtOnePhoton hCE h ≠ 0) :
    raw hCE h ell = rawOnFree hCE h hg ell := by
  simp only [raw, dif_neg hg]

theorem raw_symmetric (h : Sector 1) (ell : ℝ)
    (ψ φ : (freeEnergy hCE).domain) :
    inner ℂ (raw hCE h ell ψ) (φ : Carrier) =
      inner ℂ (ψ : Carrier) (raw hCE h ell φ) := by
  by_cases hg : sqrtOnePhoton hCE h = 0
  · rw [raw_of_zero hCE h ell hg]
    simp only [LinearMap.smul_apply, Submodule.subtype_apply, inner_smul_left,
      inner_smul_right, Complex.conj_ofReal]
  · rw [raw_of_ne_zero hCE h ell hg]
    exact rawOnFree_symmetric hCE h hg ell ψ φ

theorem raw_nonneg (h : Sector 1) (ell : ℝ) (ψ : (freeEnergy hCE).domain) :
    0 ≤ (inner ℂ (ψ : Carrier) (raw hCE h ell ψ)).re := by
  by_cases hg : sqrtOnePhoton hCE h = 0
  · rw [raw_of_zero hCE h ell hg]
    simp only [LinearMap.smul_apply, Submodule.subtype_apply, inner_smul_right,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_nonneg (rawF_nonneg _) (inner_self_nonneg (𝕜 := ℂ))
  · rw [raw_of_ne_zero hCE h ell hg]
    exact rawOnFree_nonneg hCE h hg ell ψ

theorem raw_relative_bound (h : Sector 1) (ell : ℝ)
    (ψ : (freeEnergy hCE).domain) (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    ‖raw hCE h ell ψ‖ ≤ epsilon * ‖freeEnergy hCE ψ‖ +
      (‖sqrtOnePhoton hCE h‖ + ‖h‖ ^ 2 / epsilon + rawF ell) * ‖(ψ : Carrier)‖ := by
  by_cases hg : sqrtOnePhoton hCE h = 0
  · rw [raw_of_zero hCE h ell hg]
    simp only [LinearMap.smul_apply, Submodule.subtype_apply, norm_smul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (rawF_nonneg ell)]
    have h1 := mul_nonneg hepsilon.le (norm_nonneg (freeEnergy hCE ψ))
    have h2 := mul_nonneg (add_nonneg (norm_nonneg (sqrtOnePhoton hCE h))
      (div_nonneg (sq_nonneg ‖h‖) hepsilon.le)) (norm_nonneg (ψ : Carrier))
    nlinarith
  · rw [raw_of_ne_zero hCE h ell hg]
    exact rawOnFree_relative_bound hCE h hg ell ψ epsilon hepsilon

variable {ι : Type*} [Fintype ι] (c : ι → ℝ) (h : ι → Sector 1) (ell : ι → ℝ)

def interaction : (freeEnergy hCE).domain →ₗ[ℂ] Carrier :=
  ∑ i, (c i : ℂ) • raw hCE (h i) (ell i)

theorem interaction_apply (ψ : (freeEnergy hCE).domain) :
    interaction hCE c h ell ψ = ∑ i, (c i : ℂ) • raw hCE (h i) (ell i) ψ := by
  simp only [interaction, LinearMap.sum_apply, LinearMap.smul_apply]

def totalWeight : ℝ := ∑ i, |c i|
def fieldLoad : ℝ := ∑ i, |c i| * (‖sqrtOnePhoton hCE (h i)‖ + rawF (ell i))
def energyLoad : ℝ := ∑ i, |c i| * ‖h i‖ ^ 2

theorem totalWeight_nonneg : 0 ≤ totalWeight c :=
  Finset.sum_nonneg (fun i _ => abs_nonneg (c i))

theorem fieldLoad_nonneg : 0 ≤ fieldLoad hCE c h ell :=
  Finset.sum_nonneg (fun i _ => mul_nonneg (abs_nonneg (c i))
    (add_nonneg (norm_nonneg _) (rawF_nonneg _)))

theorem energyLoad_nonneg : 0 ≤ energyLoad c h :=
  Finset.sum_nonneg (fun i _ => mul_nonneg (abs_nonneg (c i)) (sq_nonneg _))

theorem interaction_symmetric (ψ φ : (freeEnergy hCE).domain) :
    inner ℂ (interaction hCE c h ell ψ) (φ : Carrier) =
      inner ℂ (ψ : Carrier) (interaction hCE c h ell φ) := by
  rw [interaction_apply, interaction_apply, sum_inner, inner_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    raw_symmetric hCE (h i) (ell i)]

theorem interaction_nonneg (hc : ∀ i, 0 ≤ c i) (ψ : (freeEnergy hCE).domain) :
    0 ≤ (inner ℂ (ψ : Carrier) (interaction hCE c h ell ψ)).re := by
  rw [interaction_apply, inner_sum, Complex.re_sum]
  apply Finset.sum_nonneg
  intro i _
  rw [inner_smul_right, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_nonneg (hc i) (raw_nonneg hCE (h i) (ell i) ψ)

theorem interaction_relative_bound (ψ : (freeEnergy hCE).domain)
    (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    ‖interaction hCE c h ell ψ‖ ≤ totalWeight c * epsilon * ‖freeEnergy hCE ψ‖ +
      (fieldLoad hCE c h ell + energyLoad c h / epsilon) * ‖(ψ : Carrier)‖ := by
  rw [interaction_apply]
  calc
    _ ≤ ∑ i, ‖(c i : ℂ) • raw hCE (h i) (ell i) ψ‖ := norm_sum_le _ _
    _ ≤ ∑ i, |c i| * (epsilon * ‖freeEnergy hCE ψ‖ +
          (‖sqrtOnePhoton hCE (h i)‖ + ‖h i‖ ^ 2 / epsilon + rawF (ell i)) *
            ‖(ψ : Carrier)‖) := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left
        (raw_relative_bound hCE (h i) (ell i) ψ epsilon hepsilon) (abs_nonneg _)
    _ = _ := by
      simp only [totalWeight, fieldLoad, energyLoad, Finset.sum_mul, Finset.sum_div,
        ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring

end RecognitionPhysics.Derivation.Foundation.NativePhotonRawFamily
