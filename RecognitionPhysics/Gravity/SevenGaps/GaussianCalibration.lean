import RecognitionPhysics.Gravity.SevenGaps.Title1QuantumGaussian
import RecognitionPhysics.Derivation.Constants

/-! # What the regulated quadratic moments determine

The data are all the normalized second moments of one finite real symmetric
quadratic form with a positive regulator. The frequency parameter is free.
The final results explicitly take it to be the reciprocal of a positive
action scale and apply the public product identity for the native constants.
-/

namespace RecognitionPhysics.Gravity.SevenGaps.GaussianCalibration

open Title1QuantumGaussian Matrix Complex
open RecognitionPhysics.Derivation.Constants

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A B : Matrix ι ι ℝ} {a b ε δ : ℝ}

def moments (A : Matrix ι ι ℝ) (a ε : ℝ) : Matrix ι ι ℂ :=
  Matrix.of (gaussTwoPoint A a ε)

/-- Positive damping permits inversion even for a singular real form. -/
theorem recover (hA : Aᵀ = A) (a : ℝ) (hε : 0 < ε) :
    (moments A a ε)⁻¹ = regMat A a ε := by
  have eq : moments A a ε = (regMat A a ε)⁻¹ := by
    ext i j : 1
    exact gaussTwoPoint_eq_regInv hA a hε i j
  obtain ⟨U,l,h⟩ := exists_orthoDiag hA
  have hd : (regMat A a ε).det ≠ 0 := by
    rw [det_regMat h, Finset.prod_ne_zero_iff]
    exact fun k _ => mul_ne_zero two_ne_zero (modeB_ne_zero hε (l k))
  rw [eq]
  exact Matrix.inv_eq_right_inv (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd))

theorem recover_regulator (hA : Aᵀ = A) (a : ℝ) (hε : 0 < ε) (i : ι) :
    ((moments A a ε)⁻¹ i i).re = ε := by
  simp [recover hA a hε, regMat]

theorem recover_product (hA : Aᵀ = A) (a : ℝ) (hε : 0 < ε) (i j : ι) :
    -((moments A a ε)⁻¹ i j).im = a * A i j := by
  by_cases hij : i = j
  · subst j
    simp [recover hA a hε, regMat]
  simp [recover hA a hε, regMat, hij]

theorem same_moments (hA : Aᵀ = A) (hB : Bᵀ = B) (hε : 0 < ε)
    (h : ∀ i j, a * A i j = b * B i j) : moments A a ε = moments B b ε := by
  have eq : regMat A a ε = regMat B b ε := by
    ext i j : 1
    simp only [regMat, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    have e : (a : ℂ) * (A i j : ℂ) = (b : ℂ) * (B i j : ℂ) := by exact_mod_cast h i j
    rw [mul_right_comm (a : ℂ) I, mul_right_comm (b : ℂ) I, e]
  ext i j : 1
  change gaussTwoPoint A a ε i j = gaussTwoPoint B b ε i j
  rw [gaussTwoPoint_eq_regInv hA a hε, gaussTwoPoint_eq_regInv hB b hε,eq]

/-- A nonempty index type supplies a diagonal entry to read the regulator. -/
theorem moments_iff [Nonempty ι] (hA : Aᵀ = A) (hB : Bᵀ = B) (hε : 0 < ε) (hδ : 0 < δ) :
    moments A a ε = moments B b δ ↔ ε = δ ∧ ∀ i j, a * A i j = b * B i j := by
  constructor
  · intro h
    obtain ⟨i⟩ := ‹Nonempty ι›
    constructor
    · rw [← recover_regulator hA a hε i, ← recover_regulator hB b hδ i, h]
    intro j k
    rw [← recover_product hA a hε j k, ← recover_product hB b hδ j k, h]
  rintro ⟨rfl,h⟩
  exact same_moments hA hB hε h

omit [DecidableEq ι] in
/-- A shared product fixes the entire integrand before normalization. -/
theorem same_weight (h : ∀ i j, a * A i j = b * B i j) (ε : ℝ) (x : ι → ℝ) :
    fresnelWeight A a ε x = fresnelWeight B b ε x := by
  have hq : a * qf A x = b * qf B x := by
    simp only [qf, Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    calc
      _ = x i * (a * A i j) * x j := by ring
      _ = _ := by rw [h i j]; ring
  have e : (a : ℂ) * (qf A x : ℂ) = (b : ℂ) * (qf B x : ℂ) := by exact_mod_cast hq
  unfold fresnelWeight
  rw [show (a : ℂ) * I / 2 * qf A x = (b : ℂ) * I / 2 * qf B x by
    linear_combination (I / 2) * e]

omit [DecidableEq ι] in
theorem same_integrals (h : ∀ i j, a * A i j = b * B i j) (ε : ℝ) :
    gaussZ A a ε = gaussZ B b ε ∧ ∀ i j, gaussMoment A a ε i j = gaussMoment B b ε i j := by
  simp [gaussZ, gaussMoment, same_weight h ε]

/-- A common, independently fixed nonzero coefficient recovers the scalar.
A nonzero scalar then recovers every entry of the real form. -/
theorem calibrated (hA : Aᵀ = A) (hB : Bᵀ = B) (hε : 0 < ε) (hδ : 0 < δ)
    (ha : a ≠ 0) (i j : ι) (he : A i j = B i j) (hne : A i j ≠ 0)
    (h : moments A a ε = moments B b δ) : ε = δ ∧ a = b ∧ A = B := by
  haveI : Nonempty ι := ⟨i⟩
  obtain ⟨hr,hp⟩ := (moments_iff hA hB hε hδ).mp h
  have eq := hp i j
  rw [← he] at eq
  have hab : a = b := mul_right_cancel₀ hne eq
  subst b
  refine ⟨hr,rfl,?_⟩
  ext k l : 1
  exact mul_left_cancel₀ ha (hp k l)

/-- With reciprocal frequency and fixed positive κ times action, the same data
determine the product κA. The action and matrix separately may vary. -/
theorem product_iff [Nonempty ι] (hA : Aᵀ = A) (hB : Bᵀ = B)
    (hε : 0 < ε) (hδ : 0 < δ) {s t k l C : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hc : 0 < C) (hk : k * s = C) (hl : l * t = C) :
    moments A s⁻¹ ε = moments B t⁻¹ δ ↔ ε = δ ∧ ∀ i j, k * A i j = l * B i j := by
  have hks : C * s⁻¹ = k := by rw [← hk, mul_inv_cancel_right₀ (ne_of_gt hs)]
  have hlt : C * t⁻¹ = l := by rw [← hl, mul_inv_cancel_right₀ (ne_of_gt ht)]
  rw [moments_iff hA hB hε hδ]
  refine and_congr_right fun _ => ?_
  constructor
  · intro e i j
    rw [← hks, ← hlt, mul_assoc, mul_assoc, e i j]
  intro e i j
  apply mul_left_cancel₀ (ne_of_gt hc)
  rw [← mul_assoc, ← mul_assoc, hks, hlt, e i j]

/-- One nonzero calibration breaks this ambiguity for both constants. -/
theorem calibrated_pair (hA : Aᵀ = A) (hB : Bᵀ = B)
    (hε : 0 < ε) (hδ : 0 < δ) {s t k l : ℝ}
    (hs : 0 < s) (hp : k * s = l * t) (i j : ι) (he : A i j = B i j) (hne : A i j ≠ 0)
    (h : moments A s⁻¹ ε = moments B t⁻¹ δ) :
    ε = δ ∧ s = t ∧ k = l ∧ A = B := by
  obtain ⟨hr,ht,hAB⟩ := calibrated hA hB hε hδ (inv_ne_zero (ne_of_gt hs)) i j he hne h
  have eq : s = t := inv_injective ht
  rw [← eq] at hp
  exact ⟨hr,eq,mul_right_cancel₀ (ne_of_gt hs) hp,hAB⟩

/-- In the native unit convention the inverse moment matrix supplies κA
when the phase coefficient is taken to be reciprocal reduced action. -/
theorem native_calibration (hA : Aᵀ = A) (hε : 0 < ε) (i j : ι) :
    (2 * Real.pi / Real.log 2) * (-((moments A hbar⁻¹ ε)⁻¹ i j).im) =
      kappa_einstein * A i j := by
  rw [recover_product hA hbar⁻¹ hε, ← kappa_einstein_mul_hbar,
    ← mul_assoc, mul_inv_cancel_right₀ (ne_of_gt hbar_pos)]

/-- Scaling the quadratic form and action together preserves every regulated
weight. Dividing κ by the same factor preserves the constant product. -/
theorem scale_family (A : Matrix ι ι ℝ) (hA : Aᵀ = A)
    {s t k : ℝ} (hs : 0 < s) (ht : 0 < t) (hε : 0 < ε) :
    let B := t • A
    Bᵀ = B ∧ (k / t) * (t*s) = k*s ∧
    moments A s⁻¹ ε = moments B (t*s)⁻¹ ε ∧
    (∀ x, fresnelWeight A s⁻¹ ε x = fresnelWeight B (t*s)⁻¹ ε x) ∧
    (t ≠ 1 → t*s ≠ s) := by
  intro B
  have hB : Bᵀ = B := by simp [B, Matrix.transpose_smul, hA]
  have p : ∀ i j, s⁻¹ * A i j = (t*s)⁻¹ * B i j := by
    intro i j
    simp only [B, Matrix.smul_apply, smul_eq_mul]
    field_simp
  refine ⟨hB,by field_simp,same_moments hA hB hε p,same_weight p ε,?_⟩
  intro hn eq
  exact hn (mul_right_cancel₀ (ne_of_gt hs) (eq.trans (one_mul s).symm))

end
end RecognitionPhysics.Gravity.SevenGaps.GaussianCalibration
