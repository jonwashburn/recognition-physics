import RecognitionPhysics.Derivation.Foundation.NativePhotonFiniteModeFock
import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonFiniteModeEnergy

open NativePhotonFiniteModeFock RecognitionPhysics.Foundation.NativePhotonSectorOperator
open scoped BigOperators InnerProductSpace ENNReal

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local instance (n : ℕ) : NormedSpace ℂ (CoefficientSector ι n) := inferInstance
local instance : NormedSpace ℂ (ModeFock ι) := inferInstance

def occupationEnergy (freq : ι → ℝ) {n : ℕ} (ν : Occupation ι n) : ℝ :=
  ∑ k, freq k * (ν.1 k : ℝ)

theorem occupation_total_real {n : ℕ} (ν : Occupation ι n) :
    ∑ k, (ν.1 k : ℝ) = n := by
  exact_mod_cast ν.2

theorem occupationEnergy_nonneg (freq : ι → ℝ) (hfreq : ∀ k, 0 ≤ freq k)
    {n : ℕ} (ν : Occupation ι n) : 0 ≤ occupationEnergy freq ν :=
  Finset.sum_nonneg fun k _ => mul_nonneg (hfreq k) (Nat.cast_nonneg _)

theorem occupationEnergy_lower (freq : ι → ℝ) {μ : ℝ} (hμ : ∀ k, μ ≤ freq k)
    {n : ℕ} (ν : Occupation ι n) : μ * n ≤ occupationEnergy freq ν := by
  calc
    μ * n = ∑ k, μ * (ν.1 k : ℝ) := by
      rw [← Finset.mul_sum, occupation_total_real]
    _ ≤ occupationEnergy freq ν :=
      Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hμ k) (Nat.cast_nonneg _)

theorem occupationEnergy_upper (freq : ι → ℝ) {L : ℝ} (hL : ∀ k, freq k ≤ L)
    {n : ℕ} (ν : Occupation ι n) : occupationEnergy freq ν ≤ L * n := by
  calc
    occupationEnergy freq ν ≤ ∑ k, L * (ν.1 k : ℝ) :=
      Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hL k) (Nat.cast_nonneg _)
    _ = L * n := by rw [← Finset.mul_sum, occupation_total_real]

def sectorLinear (freq : ι → ℝ) (n : ℕ) :
    CoefficientSector ι n →ₗ[ℂ] CoefficientSector ι n where
  toFun c := WithLp.toLp 2 (fun ν => (occupationEnergy freq ν : ℂ) * c ν)
  map_add' c d := by
    apply PiLp.ext
    intro ν
    change (occupationEnergy freq ν : ℂ) * (c ν + d ν) = _
    exact mul_add _ _ _
  map_smul' a c := by
    apply PiLp.ext
    intro ν
    change (occupationEnergy freq ν : ℂ) * (a * c ν) = a * ((occupationEnergy freq ν : ℂ) * c ν)
    ring

def sectorEnergy (freq : ι → ℝ) (n : ℕ) :
    CoefficientSector ι n →L[ℂ] CoefficientSector ι n :=
  LinearMap.toContinuousLinearMap (sectorLinear freq n)

@[simp] theorem sectorEnergy_apply (freq : ι → ℝ) (n : ℕ)
    (c : CoefficientSector ι n) (ν : Occupation ι n) :
    sectorEnergy freq n c ν = (occupationEnergy freq ν : ℂ) * c ν := rfl

theorem sectorEnergy_isSelfAdjoint (freq : ι → ℝ) (n : ℕ) :
    IsSelfAdjoint (sectorEnergy freq n) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro c d
  rw [PiLp.inner_apply, PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro ν _
  change inner ℂ ((occupationEnergy freq ν : ℂ) * c ν) (d ν) =
    inner ℂ (c ν) ((occupationEnergy freq ν : ℂ) * d ν)
  simp only [RCLike.inner_apply', map_mul, Complex.conj_ofReal]
  ring

theorem sectorEnergy_form (freq : ι → ℝ) (n : ℕ) (c : CoefficientSector ι n) :
    (inner ℂ c (sectorEnergy freq n c)).re =
      ∑ ν : Occupation ι n, occupationEnergy freq ν * ‖c ν‖ ^ 2 := by
  rw [PiLp.inner_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro ν _
  change (inner ℂ (c ν) ((occupationEnergy freq ν : ℂ) • c ν)).re = _
  rw [inner_smul_right, inner_self_eq_norm_sq_to_K]
  simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, mul_zero, sub_zero]

theorem sectorEnergy_nonneg (freq : ι → ℝ) (hfreq : ∀ k, 0 ≤ freq k)
    (n : ℕ) (c : CoefficientSector ι n) :
    0 ≤ (inner ℂ c (sectorEnergy freq n c)).re := by
  rw [sectorEnergy_form]
  exact Finset.sum_nonneg fun ν _ =>
    mul_nonneg (occupationEnergy_nonneg freq hfreq ν) (sq_nonneg _)

theorem sectorEnergy_form_lower (freq : ι → ℝ) {μ : ℝ} (hμ : ∀ k, μ ≤ freq k)
    (n : ℕ) (c : CoefficientSector ι n) :
    μ * ((n : ℝ) * ‖c‖ ^ 2) ≤ (inner ℂ c (sectorEnergy freq n c)).re := by
  rw [sectorEnergy_form, EuclideanSpace.norm_sq_eq, ← mul_assoc, Finset.mul_sum]
  exact Finset.sum_le_sum fun ν _ =>
    mul_le_mul_of_nonneg_right (occupationEnergy_lower freq hμ ν) (sq_nonneg _)

theorem sectorEnergy_form_upper (freq : ι → ℝ) {L : ℝ} (hL : ∀ k, freq k ≤ L)
    (n : ℕ) (c : CoefficientSector ι n) :
    (inner ℂ c (sectorEnergy freq n c)).re ≤ L * ((n : ℝ) * ‖c‖ ^ 2) := by
  rw [sectorEnergy_form, EuclideanSpace.norm_sq_eq, ← mul_assoc, Finset.mul_sum]
  exact Finset.sum_le_sum fun ν _ =>
    mul_le_mul_of_nonneg_right (occupationEnergy_upper freq hL ν) (sq_nonneg _)

private theorem euclidean_norm_le {κ : Type*} [Fintype κ]
    (c d : EuclideanSpace ℂ κ) (h : ∀ ν, ‖c ν‖ ≤ ‖d ν‖) : ‖c‖ ≤ ‖d‖ := by
  apply (sq_le_sq₀ (norm_nonneg c) (norm_nonneg d)).mp
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  exact Finset.sum_le_sum fun ν _ => pow_le_pow_left₀ (norm_nonneg _) (h ν) 2

theorem modeNumberSector_norm (n : ℕ) (c : CoefficientSector ι n) :
    ‖modeNumberSector n c‖ = (n : ℝ) * ‖c‖ := by
  rw [modeNumberSector_apply, norm_smul]
  simp

theorem modeNumberSector_form (n : ℕ) (c : CoefficientSector ι n) :
    (inner ℂ c (modeNumberSector n c)).re = (n : ℝ) * ‖c‖ ^ 2 := by
  rw [modeNumberSector_apply, inner_smul_right, inner_self_eq_norm_sq_to_K]
  simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im, zero_mul, mul_zero, sub_zero]

theorem sectorEnergy_norm_upper (freq : ι → ℝ) (hfreq : ∀ k, 0 ≤ freq k)
    {L : ℝ} (hL0 : 0 ≤ L) (hL : ∀ k, freq k ≤ L)
    (n : ℕ) (c : CoefficientSector ι n) :
    ‖sectorEnergy freq n c‖ ≤ L * ‖modeNumberSector n c‖ := by
  have hLn : 0 ≤ L * (n : ℝ) := mul_nonneg hL0 (Nat.cast_nonneg _)
  have h := euclidean_norm_le (sectorEnergy freq n c) (((L * (n : ℝ) : ℝ) : ℂ) • c)
    (fun ν => by
      simp only [sectorEnergy_apply, PiLp.smul_apply, norm_mul, norm_smul,
        Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (occupationEnergy_nonneg freq hfreq ν), abs_of_nonneg hLn,
        abs_of_nonneg hL0, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
      exact mul_le_mul_of_nonneg_right (occupationEnergy_upper freq hL ν) (norm_nonneg _))
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hLn] at h
  simpa only [modeNumberSector_norm, mul_assoc] using h

theorem sectorEnergy_norm_lower (freq : ι → ℝ) {μ : ℝ} (hμ0 : 0 ≤ μ)
    (hμ : ∀ k, μ ≤ freq k) (n : ℕ) (c : CoefficientSector ι n) :
    μ * ‖modeNumberSector n c‖ ≤ ‖sectorEnergy freq n c‖ := by
  have hfreq : ∀ k, 0 ≤ freq k := fun k => hμ0.trans (hμ k)
  have hμn : 0 ≤ μ * (n : ℝ) := mul_nonneg hμ0 (Nat.cast_nonneg _)
  have h := euclidean_norm_le (((μ * (n : ℝ) : ℝ) : ℂ) • c) (sectorEnergy freq n c)
    (fun ν => by
      simp only [sectorEnergy_apply, PiLp.smul_apply, norm_mul, norm_smul,
        Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (occupationEnergy_nonneg freq hfreq ν), abs_of_nonneg hμn,
        abs_of_nonneg hμ0, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
      exact mul_le_mul_of_nonneg_right (occupationEnergy_lower freq hμ ν) (norm_nonneg _))
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hμn] at h
  simpa only [modeNumberSector_norm, mul_assoc] using h

theorem sectorEnergy_opNorm_upper (freq : ι → ℝ) (hfreq : ∀ k, 0 ≤ freq k)
    {L : ℝ} (hL0 : 0 ≤ L) (hL : ∀ k, freq k ≤ L) (n : ℕ) :
    ‖sectorEnergy freq n‖ ≤ L * n := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hL0 (Nat.cast_nonneg _))
  intro c
  simpa only [modeNumberSector_norm, mul_assoc] using
    sectorEnergy_norm_upper freq hfreq hL0 hL n c

def energyOperator (freq : ι → ℝ) : ModeFock ι →ₗ.[ℂ] ModeFock ι :=
  RecognitionPhysics.Foundation.NativePhotonSectorOperator.operator (sectorEnergy freq)

theorem energyOperator_domain (freq : ι → ℝ) (ψ : ModeFock ι) :
    ψ ∈ (energyOperator freq).domain ↔
      Memℓp (fun n : ℕ => sectorEnergy freq n (ψ n)) 2 := Iff.rfl

@[simp] theorem energyOperator_apply (freq : ι → ℝ)
    (ψ : (energyOperator freq).domain) (n : ℕ) :
    energyOperator freq ψ n = sectorEnergy freq n ((ψ : ModeFock ι) n) := rfl

theorem energyOperator_denseDomain (freq : ι → ℝ) :
    Dense ((energyOperator freq).domain : Set (ModeFock ι)) :=
  operator_denseDomain (sectorEnergy freq)

theorem energyOperator_isSelfAdjoint (freq : ι → ℝ) : IsSelfAdjoint (energyOperator freq) :=
  operator_isSelfAdjoint (sectorEnergy freq) (sectorEnergy_isSelfAdjoint freq)

theorem energyOperator_nonneg (freq : ι → ℝ) (hfreq : ∀ k, 0 ≤ freq k)
    (ψ : (energyOperator freq).domain) :
    0 ≤ (inner ℂ (ψ : ModeFock ι) (energyOperator freq ψ)).re :=
  operator_nonneg (sectorEnergy freq) (sectorEnergy_nonneg freq hfreq) ψ

private theorem memℓp_of_norm_bound
    (f g : ∀ n : ℕ, CoefficientSector ι n) {C : ℝ} (hC : 0 ≤ C)
    (hg : Memℓp g 2) (h : ∀ n, ‖f n‖ ≤ C * ‖g n‖) : Memℓp f 2 := by
  have hs : Summable (fun n => ‖g n‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      hg.summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  have hf : Summable (fun n => ‖f n‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun n => sq_nonneg _) (fun n => by
      calc
        ‖f n‖ ^ 2 ≤ (C * ‖g n‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (h n) 2
        _ = C ^ 2 * ‖g n‖ ^ 2 := mul_pow _ _ _) (hs.mul_left (C ^ 2))
  apply memℓp_gen
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hf

theorem numberDomain_le_energyDomain (freq : ι → ℝ) (hfreq : ∀ k, 0 ≤ freq k)
    {L : ℝ} (hL0 : 0 ≤ L) (hL : ∀ k, freq k ≤ L) :
    (modeNumberOperator (ι := ι)).domain ≤ (energyOperator freq).domain := by
  intro ψ hψ
  exact memℓp_of_norm_bound
    (fun n => sectorEnergy freq n (ψ n)) (fun n => modeNumberSector n (ψ n)) hL0 hψ
    (fun n => sectorEnergy_norm_upper freq hfreq hL0 hL n (ψ n))

theorem energyDomain_le_numberDomain (freq : ι → ℝ) {μ : ℝ} (hμ0 : 0 < μ)
    (hμ : ∀ k, μ ≤ freq k) :
    (energyOperator freq).domain ≤ (modeNumberOperator (ι := ι)).domain := by
  intro ψ hψ
  apply memℓp_of_norm_bound
    (fun n => modeNumberSector n (ψ n)) (fun n => sectorEnergy freq n (ψ n))
    (inv_nonneg.mpr hμ0.le) hψ
  intro n
  calc
    ‖modeNumberSector n (ψ n)‖ = μ⁻¹ * (μ * ‖modeNumberSector n (ψ n)‖) := by
      rw [← mul_assoc, inv_mul_cancel₀ hμ0.ne', one_mul]
    _ ≤ μ⁻¹ * ‖sectorEnergy freq n (ψ n)‖ :=
      mul_le_mul_of_nonneg_left (sectorEnergy_norm_lower freq hμ0.le hμ n (ψ n))
        (inv_nonneg.mpr hμ0.le)

theorem energyDomain_eq_numberDomain (freq : ι → ℝ) {μ L : ℝ}
    (hμ0 : 0 < μ) (hL0 : 0 ≤ L)
    (hμ : ∀ k, μ ≤ freq k) (hL : ∀ k, freq k ≤ L) :
    (energyOperator freq).domain = (modeNumberOperator (ι := ι)).domain :=
  le_antisymm (energyDomain_le_numberDomain freq hμ0 hμ)
    (numberDomain_le_energyDomain freq (fun k => hμ0.le.trans (hμ k)) hL0 hL)

def energyOfNumber (freq : ι → ℝ) (hfreq : ∀ k, 0 ≤ freq k)
    {L : ℝ} (hL0 : 0 ≤ L) (hL : ∀ k, freq k ≤ L)
    (ψ : (modeNumberOperator (ι := ι)).domain) : (energyOperator freq).domain :=
  ⟨(ψ : ModeFock ι), numberDomain_le_energyDomain freq hfreq hL0 hL ψ.property⟩

private theorem lp_norm_bound (x y : ModeFock ι) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ n, ‖x n‖ ≤ C * ‖y n‖) : ‖x‖ ≤ C * ‖y‖ := by
  have hx : HasSum (fun n => ‖x n‖ ^ 2) (‖x‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) x
  have hy : HasSum (fun n => ‖y n‖ ^ 2) (‖y‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) y
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
  rw [mul_pow]
  apply hasSum_le _ hx (hy.mul_left (C ^ 2))
  intro n
  simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (h n) 2

theorem energy_norm_upper (freq : ι → ℝ) (hfreq : ∀ k, 0 ≤ freq k)
    {L : ℝ} (hL0 : 0 ≤ L) (hL : ∀ k, freq k ≤ L)
    (ψ : (modeNumberOperator (ι := ι)).domain) :
    ‖energyOperator freq (energyOfNumber freq hfreq hL0 hL ψ)‖ ≤ L * ‖modeNumberOperator ψ‖ :=
  lp_norm_bound _ _ hL0 fun n =>
    sectorEnergy_norm_upper freq hfreq hL0 hL n ((ψ : ModeFock ι) n)

theorem energy_norm_lower (freq : ι → ℝ) {μ L : ℝ}
    (hμ0 : 0 < μ) (hL0 : 0 ≤ L)
    (hμ : ∀ k, μ ≤ freq k) (hL : ∀ k, freq k ≤ L)
    (ψ : (modeNumberOperator (ι := ι)).domain) :
    μ * ‖modeNumberOperator ψ‖ ≤
      ‖energyOperator freq (energyOfNumber freq (fun k => hμ0.le.trans (hμ k)) hL0 hL ψ)‖ := by
  let e := energyOperator freq (energyOfNumber freq (fun k => hμ0.le.trans (hμ k)) hL0 hL ψ)
  have h : ‖modeNumberOperator ψ‖ ≤ μ⁻¹ * ‖e‖ := by
    apply lp_norm_bound _ _ (inv_nonneg.mpr hμ0.le)
    intro n
    calc
      ‖modeNumberOperator ψ n‖ = μ⁻¹ * (μ * ‖modeNumberOperator ψ n‖) := by
        rw [← mul_assoc, inv_mul_cancel₀ hμ0.ne', one_mul]
      _ ≤ μ⁻¹ * ‖e n‖ := mul_le_mul_of_nonneg_left
        (sectorEnergy_norm_lower freq hμ0.le hμ n ((ψ : ModeFock ι) n))
        (inv_nonneg.mpr hμ0.le)
  have h' := mul_le_mul_of_nonneg_left h hμ0.le
  simpa only [← mul_assoc, mul_inv_cancel₀ hμ0.ne', one_mul] using h'

theorem energy_form_bounds (freq : ι → ℝ) {μ L : ℝ}
    (hμ0 : 0 < μ) (hL0 : 0 ≤ L)
    (hμ : ∀ k, μ ≤ freq k) (hL : ∀ k, freq k ≤ L)
    (ψ : (modeNumberOperator (ι := ι)).domain) :
    let e := energyOperator freq (energyOfNumber freq (fun k => hμ0.le.trans (hμ k)) hL0 hL ψ)
    μ * (inner ℂ (ψ : ModeFock ι) (modeNumberOperator ψ)).re ≤
      (inner ℂ (ψ : ModeFock ι) e).re ∧
    (inner ℂ (ψ : ModeFock ι) e).re ≤
      L * (inner ℂ (ψ : ModeFock ι) (modeNumberOperator ψ)).re := by
  dsimp only
  let e := energyOperator freq (energyOfNumber freq (fun k => hμ0.le.trans (hμ k)) hL0 hL ψ)
  have he := Complex.hasSum_re (lp.hasSum_inner (𝕜 := ℂ) (ψ : ModeFock ι) e)
  have hn := Complex.hasSum_re
    (lp.hasSum_inner (𝕜 := ℂ) (ψ : ModeFock ι) (modeNumberOperator ψ))
  constructor
  · apply hasSum_le _ (hn.mul_left μ) he
    intro n
    change μ * (inner ℂ ((ψ : ModeFock ι) n)
      (modeNumberSector n ((ψ : ModeFock ι) n))).re ≤ _
    rw [modeNumberSector_form]
    exact sectorEnergy_form_lower freq hμ n ((ψ : ModeFock ι) n)
  · apply hasSum_le _ he (hn.mul_left L)
    intro n
    change _ ≤ L * (inner ℂ ((ψ : ModeFock ι) n)
      (modeNumberSector n ((ψ : ModeFock ι) n))).re
    rw [modeNumberSector_form]
    exact sectorEnergy_form_upper freq hL n ((ψ : ModeFock ι) n)

end
end RecognitionPhysics.Derivation.Foundation.NativePhotonFiniteModeEnergy
