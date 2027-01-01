import Mathlib

namespace RecognitionPhysics
namespace Quantum
namespace PureTwoQubit
namespace EntropyConcurrence

open Real Complex

noncomputable section

def concurrence (A : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  2 * ‖Matrix.det A‖

theorem concurrence_nonneg (A : Matrix (Fin 2) (Fin 2) ℂ) :
    0 ≤ concurrence A := by
  unfold concurrence
  have h : 0 ≤ ‖Matrix.det A‖ := norm_nonneg _
  linarith

theorem concurrence_eq_zero_iff_det_zero (A : Matrix (Fin 2) (Fin 2) ℂ) :
    concurrence A = 0 ↔ Matrix.det A = 0 := by
  unfold concurrence
  constructor
  · intro h
    have : ‖Matrix.det A‖ = 0 := by linarith [norm_nonneg (Matrix.det A)]
    exact norm_eq_zero.mp this
  · intro h
    rw [h]
    simp

theorem concurrence_pos_iff_det_ne_zero (A : Matrix (Fin 2) (Fin 2) ℂ) :
    0 < concurrence A ↔ Matrix.det A ≠ 0 := by
  rw [show (0 : ℝ) < concurrence A ↔ concurrence A ≠ 0 from
    ⟨fun h => h.ne', fun h => lt_of_le_of_ne (concurrence_nonneg A) (Ne.symm h)⟩,
    Ne, concurrence_eq_zero_iff_det_zero]

def frobeniusNormSq (A : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  ∑ i, ∑ j, Complex.normSq (A i j)

def reducedDensity (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  fun i k => ∑ j, A i j * (starRingEnd ℂ) (A k j)

theorem reducedDensity_trace_eq_frobenius
    (A : Matrix (Fin 2) (Fin 2) ℂ) :
    reducedDensity A 0 0 + reducedDensity A 1 1 =
      (frobeniusNormSq A : ℂ) := by
  unfold reducedDensity frobeniusNormSq
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [Complex.mul_conj]

theorem reducedDensity_trace_eq_one_of_normalized
    (A : Matrix (Fin 2) (Fin 2) ℂ)
    (hNorm : frobeniusNormSq A = 1) :
    reducedDensity A 0 0 + reducedDensity A 1 1 = 1 := by
  rw [reducedDensity_trace_eq_frobenius A, hNorm]
  norm_num

theorem reducedDensity_det_eq_normSq_det
    (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.det (reducedDensity A) = (Complex.normSq (Matrix.det A) : ℂ) := by
  rw [Matrix.det_fin_two]
  unfold reducedDensity
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  rw [Matrix.det_fin_two A]
  change
    (A 0 0 * (starRingEnd ℂ) (A 0 0) + A 0 1 * (starRingEnd ℂ) (A 0 1)) *
          (A 1 0 * (starRingEnd ℂ) (A 1 0) + A 1 1 * (starRingEnd ℂ) (A 1 1)) -
        (A 0 0 * (starRingEnd ℂ) (A 1 0) + A 0 1 * (starRingEnd ℂ) (A 1 1)) *
          (A 1 0 * (starRingEnd ℂ) (A 0 0) + A 1 1 * (starRingEnd ℂ) (A 0 1)) =
      ((Complex.normSq (A 0 0 * A 1 1 - A 0 1 * A 1 0) : ℝ) : ℂ)
  rw [Complex.normSq_eq_conj_mul_self]
  simp only [map_sub, map_mul]
  ring

theorem reducedDensity_det_eq_norm_det_sq
    (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.det (reducedDensity A) = (‖Matrix.det A‖ ^ 2 : ℂ) := by
  rw [reducedDensity_det_eq_normSq_det]
  rw [Complex.normSq_eq_norm_sq]
  norm_cast

theorem reducedDensity_det_eq_concurrence_sq_div_four
    (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.det (reducedDensity A) = ((concurrence A) ^ 2 / 4 : ℝ) := by
  rw [reducedDensity_det_eq_norm_det_sq]
  unfold concurrence
  norm_num
  ring

theorem reducedDensity_det_ne_zero_of_concurrence_pos
    (A : Matrix (Fin 2) (Fin 2) ℂ)
    (hC : 0 < concurrence A) :
    Matrix.det (reducedDensity A) ≠ 0 := by
  rw [reducedDensity_det_eq_concurrence_sq_div_four]
  have hC_ne : concurrence A ≠ 0 := hC.ne'
  have hsq_ne : (concurrence A) ^ 2 ≠ 0 := pow_ne_zero 2 hC_ne
  exact_mod_cast div_ne_zero hsq_ne (by norm_num : (4 : ℝ) ≠ 0)

theorem reducedDensity_discriminant_eq_one_sub_concurrence_sq
    (A : Matrix (Fin 2) (Fin 2) ℂ)
    (_hNorm : frobeniusNormSq A = 1) :
    (1 : ℂ) - 4 * Matrix.det (reducedDensity A) =
      ((1 - (concurrence A) ^ 2 : ℝ) : ℂ) := by
  rw [reducedDensity_det_eq_concurrence_sq_div_four]
  norm_num
  ring

def lambdaPlus (C : ℝ) : ℝ :=
  (1 + Real.sqrt (1 - C ^ 2)) / 2

def lambdaMinus (C : ℝ) : ℝ :=
  (1 - Real.sqrt (1 - C ^ 2)) / 2

theorem lambdaPlus_add_lambdaMinus (C : ℝ) :
    lambdaPlus C + lambdaMinus C = 1 := by
  unfold lambdaPlus lambdaMinus
  ring

theorem lambdaPlus_mul_lambdaMinus
    {C : ℝ} (hdisc : 0 ≤ 1 - C ^ 2) :
    lambdaPlus C * lambdaMinus C = C ^ 2 / 4 := by
  unfold lambdaPlus lambdaMinus
  have hs : (Real.sqrt (1 - C ^ 2)) ^ 2 = 1 - C ^ 2 := by
    exact Real.sq_sqrt hdisc
  nlinarith

theorem lambdaPair_sum_product_of_concurrence_unit_interval
    {C : ℝ} (hC_nonneg : 0 ≤ C) (hC_le : C ≤ 1) :
    lambdaPlus C + lambdaMinus C = 1 ∧
      lambdaPlus C * lambdaMinus C = C ^ 2 / 4 := by
  refine ⟨lambdaPlus_add_lambdaMinus C, ?_⟩
  have hdisc : 0 ≤ 1 - C ^ 2 := by
    nlinarith [sq_nonneg C, hC_nonneg, hC_le]
  exact lambdaPlus_mul_lambdaMinus hdisc

def binaryEntropy (p : ℝ) : ℝ :=
  -p * Real.log p - (1 - p) * Real.log (1 - p)

theorem binaryEntropy_zero_left : binaryEntropy 0 = 0 := by
  unfold binaryEntropy
  simp [Real.log_one]

theorem binaryEntropy_zero_right : binaryEntropy 1 = 0 := by
  unfold binaryEntropy
  simp [Real.log_one]

theorem binaryEntropy_symm (p : ℝ) : binaryEntropy (1 - p) = binaryEntropy p := by
  unfold binaryEntropy
  ring_nf

theorem binaryEntropy_pos_of_open_unit_interval
    {p : ℝ} (h0 : 0 < p) (h1 : p < 1) :
    0 < binaryEntropy p := by
  unfold binaryEntropy

  have h1mp : 0 < 1 - p := by linarith
  have hpt1 : p < 1 := h1
  have hpt2 : 1 - p ≤ 1 := by linarith
  have hp_log_neg : Real.log p < 0 := Real.log_neg h0 h1
  have h_first_pos : 0 < -p * Real.log p := by
    have : Real.log p < 0 := hp_log_neg
    nlinarith [h0, this]

  have h1mp_log_le : Real.log (1 - p) ≤ 0 := by
    by_cases h_eq : 1 - p = 1
    · rw [h_eq]; simp [Real.log_one]
    · have h1mp_lt : 1 - p < 1 := lt_of_le_of_ne hpt2 h_eq
      exact (Real.log_neg h1mp h1mp_lt).le
  have h_second_nonneg : 0 ≤ -(1 - p) * Real.log (1 - p) := by
    nlinarith [h1mp, h1mp_log_le]
  linarith [h_first_pos, h_second_nonneg]

theorem inner_radius_lt_one_of_pos_concurrence
    {C : ℝ} (hC_pos : 0 < C) (hC_le : C ≤ 1) :
    (1 + Real.sqrt (1 - C ^ 2)) / 2 < 1 := by

  have hC_sq_pos : 0 < C ^ 2 := by positivity
  have h_arg_lt_one : 1 - C ^ 2 < 1 := by linarith
  have h_arg_nonneg : 0 ≤ 1 - C ^ 2 := by
    have : C ^ 2 ≤ 1 := by
      have : C ^ 2 ≤ 1 ^ 2 := by
        apply sq_le_sq'
        · linarith
        · exact hC_le
      simpa using this
    linarith
  have h_sqrt_lt_one : Real.sqrt (1 - C ^ 2) < 1 := by
    have h_sqrt_lt_sqrt : Real.sqrt (1 - C ^ 2) < Real.sqrt 1 :=
      Real.sqrt_lt_sqrt h_arg_nonneg h_arg_lt_one
    simpa [Real.sqrt_one] using h_sqrt_lt_sqrt
  linarith

theorem inner_radius_in_unit_interval_of_pos_concurrence
    {C : ℝ} (hC_pos : 0 < C) (hC_le : C ≤ 1) :
    (1 : ℝ) / 2 ≤ (1 + Real.sqrt (1 - C ^ 2)) / 2 ∧
      (1 + Real.sqrt (1 - C ^ 2)) / 2 < 1 := by
  refine ⟨?_, inner_radius_lt_one_of_pos_concurrence hC_pos hC_le⟩
  have h_arg_nonneg : 0 ≤ 1 - C ^ 2 := by
    have hCsq_le_one : C ^ 2 ≤ 1 := by
      have : C ^ 2 ≤ 1 ^ 2 := by
        apply sq_le_sq'
        · linarith
        · exact hC_le
      simpa using this
    linarith
  have h_sqrt_nonneg : 0 ≤ Real.sqrt (1 - C ^ 2) := Real.sqrt_nonneg _
  linarith

theorem binaryEntropy_inner_radius_pos_of_concurrence
    {C : ℝ} (hC_pos : 0 < C) (hC_le : C ≤ 1) :
    0 < binaryEntropy ((1 + Real.sqrt (1 - C ^ 2)) / 2) := by
  obtain ⟨h_lo, h_hi⟩ := inner_radius_in_unit_interval_of_pos_concurrence hC_pos hC_le
  apply binaryEntropy_pos_of_open_unit_interval
  · linarith
  · exact h_hi

theorem reducedDensity_eq_mul_conjTranspose
    (A : Matrix (Fin 2) (Fin 2) ℂ) :
    reducedDensity A = A * A.conjTranspose := by
  ext i k
  simp only [reducedDensity, Matrix.mul_apply, Matrix.conjTranspose_apply, starRingEnd_apply]

theorem reducedDensity_isHermitian
    (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (reducedDensity A).IsHermitian := by
  rw [reducedDensity_eq_mul_conjTranspose]
  exact Matrix.isHermitian_mul_conjTranspose_self A

theorem reducedDensity_trace_eq_frobenius_complex
    (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (reducedDensity A).trace = (frobeniusNormSq A : ℂ) := by
  rw [Matrix.trace_fin_two, reducedDensity_trace_eq_frobenius A]

theorem reducedDensity_trace_eq_one_of_normalized_complex
    (A : Matrix (Fin 2) (Fin 2) ℂ)
    (hNorm : frobeniusNormSq A = 1) :
    (reducedDensity A).trace = 1 := by
  rw [reducedDensity_trace_eq_frobenius_complex A, hNorm]
  norm_num

private theorem lambdaPlus_sub_lambdaMinus (C : ℝ) :
    lambdaPlus C - lambdaMinus C = Real.sqrt (1 - C ^ 2) := by
  unfold lambdaPlus lambdaMinus
  ring

private theorem lambdaPlus_ge_lambdaMinus {C : ℝ} (_hdisc : 0 ≤ 1 - C ^ 2) :
    lambdaMinus C ≤ lambdaPlus C := by
  unfold lambdaPlus lambdaMinus
  linarith [Real.sqrt_nonneg (1 - C ^ 2)]

private theorem sum_product_implies_quadratic
    {x y p : ℝ} (hsum : x + y = 1) (hprod : x * y = p) :
    x ^ 2 - x + p = 0 := by
  have hy : y = 1 - x := by linarith
  rw [hy] at hprod
  nlinarith

private theorem eq_lambdaPlus_or_lambdaMinus_of_quadratic
    {C x : ℝ} (hdisc : 0 ≤ 1 - C ^ 2)
    (hx : x ^ 2 - x + C ^ 2 / 4 = 0) :
    x = lambdaPlus C ∨ x = lambdaMinus C := by
  unfold lambdaPlus lambdaMinus
  have hs : Real.sqrt (1 - C ^ 2) ^ 2 = 1 - C ^ 2 := Real.sq_sqrt hdisc
  have hfac :
      (x - (1 + Real.sqrt (1 - C ^ 2)) / 2) *
          (x - (1 - Real.sqrt (1 - C ^ 2)) / 2) = 0 := by
    nlinarith [Real.sqrt_nonneg (1 - C ^ 2), hs]
  rcases mul_eq_zero.mp hfac with h1 | h2
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

private theorem eigenvalues_fin_two_sum_eq_of_complex_sum
    {e0 e1 t : ℝ} (h : (e0 : ℂ) + (e1 : ℂ) = (t : ℂ)) :
    e0 + e1 = t := by
  rw [← Complex.ofReal_add] at h
  exact Complex.ofReal_injective h

private theorem eigenvalues_fin_two_prod_eq_of_complex_prod
    {e0 e1 p : ℝ} (h : (e0 : ℂ) * (e1 : ℂ) = (p : ℂ)) :
    e0 * e1 = p := by
  rw [← Complex.ofReal_mul] at h
  exact Complex.ofReal_injective h

private theorem reducedDensity_eigenvalues_sum_eq_one
    (A : Matrix (Fin 2) (Fin 2) ℂ)
    (hNorm : frobeniusNormSq A = 1) :
    let hρ := reducedDensity_isHermitian A
    hρ.eigenvalues 0 + hρ.eigenvalues 1 = 1 := by
  intro hρ
  have htrace := hρ.trace_eq_sum_eigenvalues
  rw [reducedDensity_trace_eq_one_of_normalized_complex A hNorm, Fin.sum_univ_two] at htrace
  exact eigenvalues_fin_two_sum_eq_of_complex_sum htrace.symm

private theorem reducedDensity_eigenvalues_prod_eq_concurrence_sq_div_four
    (A : Matrix (Fin 2) (Fin 2) ℂ) :
    let hρ := reducedDensity_isHermitian A
    hρ.eigenvalues 0 * hρ.eigenvalues 1 = (concurrence A) ^ 2 / 4 := by
  intro hρ
  have hdet := hρ.det_eq_prod_eigenvalues
  rw [reducedDensity_det_eq_concurrence_sq_div_four A, Fin.prod_univ_two] at hdet
  exact eigenvalues_fin_two_prod_eq_of_complex_prod hdet.symm

private theorem concurrence_sq_le_one_of_normalized
    (A : Matrix (Fin 2) (Fin 2) ℂ)
    (hNorm : frobeniusNormSq A = 1) :
    (concurrence A) ^ 2 ≤ 1 := by
  let hρ := reducedDensity_isHermitian A
  have hsum := reducedDensity_eigenvalues_sum_eq_one A hNorm
  have hprod := reducedDensity_eigenvalues_prod_eq_concurrence_sq_div_four A
  nlinarith [sq_nonneg (hρ.eigenvalues 0 - hρ.eigenvalues 1), hsum, hprod]

theorem concurrence_le_one_of_normalized
    (A : Matrix (Fin 2) (Fin 2) ℂ)
    (hNorm : frobeniusNormSq A = 1) :
    concurrence A ≤ 1 := by
  nlinarith [sq_nonneg (concurrence A), concurrence_nonneg A,
    concurrence_sq_le_one_of_normalized A hNorm]

private theorem reducedDensity_eigenvalues_eq_lambda_or_swap
    (A : Matrix (Fin 2) (Fin 2) ℂ)
    (hNorm : frobeniusNormSq A = 1) :
    let hρ := reducedDensity_isHermitian A
    let C := concurrence A
    (hρ.eigenvalues 0 = lambdaPlus C ∧ hρ.eigenvalues 1 = lambdaMinus C) ∨
      (hρ.eigenvalues 0 = lambdaMinus C ∧ hρ.eigenvalues 1 = lambdaPlus C) := by
  intro hρ C
  have hC := concurrence_le_one_of_normalized A hNorm
  have hdisc : 0 ≤ 1 - C ^ 2 := by
    nlinarith [sq_nonneg C, concurrence_nonneg A, hC]
  have hsum := reducedDensity_eigenvalues_sum_eq_one A hNorm
  have hprod := reducedDensity_eigenvalues_prod_eq_concurrence_sq_div_four A
  have h0q :
      hρ.eigenvalues 0 ^ 2 - hρ.eigenvalues 0 + C ^ 2 / 4 = 0 :=
    sum_product_implies_quadratic hsum hprod
  have h0 := eq_lambdaPlus_or_lambdaMinus_of_quadratic hdisc h0q
  rcases h0 with h0plus | h0minus
  · exact Or.inl ⟨h0plus, by linarith [hsum, lambdaPlus_add_lambdaMinus C]⟩
  · exact Or.inr ⟨h0minus, by linarith [hsum, lambdaPlus_add_lambdaMinus C]⟩

def reducedDensityVonNeumannEntropy
    (A : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  let hρ := reducedDensity_isHermitian A
  (-∑ i : Fin 2, hρ.eigenvalues i * Real.log (hρ.eigenvalues i))

private theorem binaryEntropy_eq_neg_sum_lambda
    {C : ℝ} (_hC_nonneg : 0 ≤ C) (_hC_le : C ≤ 1) :
    binaryEntropy (lambdaPlus C) =
      -(lambdaPlus C * Real.log (lambdaPlus C) +
          lambdaMinus C * Real.log (lambdaMinus C)) := by
  have h1 : lambdaMinus C = 1 - lambdaPlus C := by
    linarith [lambdaPlus_add_lambdaMinus C]
  unfold binaryEntropy
  rw [h1]
  ring

def PureTwoQubitReducedEntropyTarget
    (vonNeumannEntropy : Matrix (Fin 2) (Fin 2) ℂ → ℝ) : Prop :=
  ∀ (A : Matrix (Fin 2) (Fin 2) ℂ),
    (∑ i, ∑ j, Complex.normSq (A i j)) = 1 →
    vonNeumannEntropy A =
      binaryEntropy ((1 + Real.sqrt (1 - (concurrence A) ^ 2)) / 2)

theorem pureTwoQubitReducedEntropyTarget_holds :
    PureTwoQubitReducedEntropyTarget reducedDensityVonNeumannEntropy := by
  intro A hNorm
  have hNorm' : frobeniusNormSq A = 1 := by
    simpa [frobeniusNormSq] using hNorm
  have hC := concurrence_le_one_of_normalized A hNorm'
  rcases reducedDensity_eigenvalues_eq_lambda_or_swap A hNorm' with h | h
  · simp only [reducedDensityVonNeumannEntropy]
    rw [Fin.sum_univ_two, h.1, h.2]
    rw [← binaryEntropy_eq_neg_sum_lambda (concurrence_nonneg A) hC]
    unfold lambdaPlus
    rfl
  · simp only [reducedDensityVonNeumannEntropy]
    rw [Fin.sum_univ_two, h.1, h.2]
    have hneg := binaryEntropy_eq_neg_sum_lambda (concurrence_nonneg A) hC
    have hadd :
        lambdaMinus (concurrence A) * Real.log (lambdaMinus (concurrence A)) +
            lambdaPlus (concurrence A) * Real.log (lambdaPlus (concurrence A)) =
          lambdaPlus (concurrence A) * Real.log (lambdaPlus (concurrence A)) +
            lambdaMinus (concurrence A) * Real.log (lambdaMinus (concurrence A)) := by
      ac_rfl
    rw [hadd, ← hneg]
    unfold lambdaPlus
    rfl

theorem pure_two_qubit_entropy_eq_binaryEntropy_inner_radius
    (A : Matrix (Fin 2) (Fin 2) ℂ)
    (hNorm : (∑ i, ∑ j, Complex.normSq (A i j)) = 1) :
    reducedDensityVonNeumannEntropy A =
      binaryEntropy ((1 + Real.sqrt (1 - (concurrence A) ^ 2)) / 2) :=
  pureTwoQubitReducedEntropyTarget_holds A hNorm

abbrev PureTwoQubitReducedEntropyTargetDef :=
  PureTwoQubitReducedEntropyTarget

theorem pure_two_qubit_entropy_positive_of_concurrence_positive
    {vonNeumannEntropy : Matrix (Fin 2) (Fin 2) ℂ → ℝ}
    (hVN : PureTwoQubitReducedEntropyTarget vonNeumannEntropy)
    (A : Matrix (Fin 2) (Fin 2) ℂ)
    (hNorm : (∑ i, ∑ j, Complex.normSq (A i j)) = 1)
    (hC_pos : 0 < concurrence A)
    (hC_le : concurrence A ≤ 1) :
    0 < vonNeumannEntropy A := by
  rw [hVN A hNorm]
  exact binaryEntropy_inner_radius_pos_of_concurrence hC_pos hC_le

theorem pure_two_qubit_entropy_positive_unconditional
    (A : Matrix (Fin 2) (Fin 2) ℂ)
    (hNorm : (∑ i, ∑ j, Complex.normSq (A i j)) = 1)
    (hC_pos : 0 < concurrence A) :
    0 < reducedDensityVonNeumannEntropy A := by
  have hNorm' : frobeniusNormSq A = 1 := by simpa [frobeniusNormSq] using hNorm
  exact pure_two_qubit_entropy_positive_of_concurrence_positive
    pureTwoQubitReducedEntropyTarget_holds A hNorm hC_pos
    (concurrence_le_one_of_normalized A hNorm')

structure PureTwoQubitConcurrenceEntropyCert where

  concurrence_nonneg :
    ∀ A : Matrix (Fin 2) (Fin 2) ℂ, 0 ≤ concurrence A

  concurrence_zero_iff_det_zero :
    ∀ A : Matrix (Fin 2) (Fin 2) ℂ,
      concurrence A = 0 ↔ Matrix.det A = 0

  reduced_trace :
    ∀ A : Matrix (Fin 2) (Fin 2) ℂ,
      reducedDensity A 0 0 + reducedDensity A 1 1 =
        (frobeniusNormSq A : ℂ)

  reduced_det :
    ∀ A : Matrix (Fin 2) (Fin 2) ℂ,
      Matrix.det (reducedDensity A) = ((concurrence A) ^ 2 / 4 : ℝ)

  lambda_pair_sum_product :
    ∀ {C : ℝ}, 0 ≤ C → C ≤ 1 →
      lambdaPlus C + lambdaMinus C = 1 ∧
        lambdaPlus C * lambdaMinus C = C ^ 2 / 4

  binary_entropy_pos :
    ∀ {p : ℝ}, 0 < p → p < 1 → 0 < binaryEntropy p

  inner_radius_in_unit_interval :
    ∀ {C : ℝ}, 0 < C → C ≤ 1 →
      (1 : ℝ) / 2 ≤ (1 + Real.sqrt (1 - C ^ 2)) / 2 ∧
        (1 + Real.sqrt (1 - C ^ 2)) / 2 < 1

  entropy_pos_unconditional :
    ∀ (A : Matrix (Fin 2) (Fin 2) ℂ)
      (_hNorm : (∑ i, ∑ j, Complex.normSq (A i j)) = 1)
      (_hC_pos : 0 < concurrence A),
      0 < reducedDensityVonNeumannEntropy A

  reduced_entropy_target :
    PureTwoQubitReducedEntropyTarget reducedDensityVonNeumannEntropy

  entropy_pos_conditional :
    ∀ {vonNeumannEntropy : Matrix (Fin 2) (Fin 2) ℂ → ℝ}
      (_hVN : PureTwoQubitReducedEntropyTarget vonNeumannEntropy)
      (A : Matrix (Fin 2) (Fin 2) ℂ)
      (_hNorm : (∑ i, ∑ j, Complex.normSq (A i j)) = 1)
      (_hC_pos : 0 < concurrence A) (_hC_le : concurrence A ≤ 1),
      0 < vonNeumannEntropy A

noncomputable def pureTwoQubitConcurrenceEntropyCert :
    PureTwoQubitConcurrenceEntropyCert where
  concurrence_nonneg := concurrence_nonneg
  concurrence_zero_iff_det_zero := concurrence_eq_zero_iff_det_zero
  reduced_trace := reducedDensity_trace_eq_frobenius
  reduced_det := reducedDensity_det_eq_concurrence_sq_div_four
  lambda_pair_sum_product := lambdaPair_sum_product_of_concurrence_unit_interval
  binary_entropy_pos := binaryEntropy_pos_of_open_unit_interval
  inner_radius_in_unit_interval :=
    inner_radius_in_unit_interval_of_pos_concurrence
  entropy_pos_unconditional := pure_two_qubit_entropy_positive_unconditional
  reduced_entropy_target := pureTwoQubitReducedEntropyTarget_holds
  entropy_pos_conditional :=
    pure_two_qubit_entropy_positive_of_concurrence_positive

theorem pureTwoQubitConcurrenceEntropyCert_inhabited :
    Nonempty PureTwoQubitConcurrenceEntropyCert :=
  ⟨pureTwoQubitConcurrenceEntropyCert⟩

end

end EntropyConcurrence
end PureTwoQubit
end Quantum
end RecognitionPhysics
