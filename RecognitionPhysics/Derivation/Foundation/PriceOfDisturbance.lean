import Mathlib
import RecognitionPhysics.Derivation.Foundation.JointReadingIsCommuting

namespace RecognitionPhysics.Derivation
namespace Foundation
namespace PriceOfDisturbance

open scoped BigOperators
open RecognitionPhysics.Derivation.Foundation.ReadingIsOrthogonal
open RecognitionPhysics.Derivation.Foundation.JointReadingIsCommuting

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma outcomePart_true_eq (B : Module.End ℝ E) :
    outcomePart true B = (2:ℝ)⁻¹ • ((1 : Module.End ℝ E) + B) := by
  simp [outcomePart]

lemma outcomePart_false_eq (B : Module.End ℝ E) :
    outcomePart false B = (2:ℝ)⁻¹ • ((1 : Module.End ℝ E) - B) := by
  simp [outcomePart, sub_eq_add_neg]

lemma sandwich_sum (B P : Module.End ℝ E) :
    outcomePart false B * P * outcomePart true B
        + outcomePart true B * P * outcomePart false B
      = (2:ℝ)⁻¹ • (P - B * P * B) := by
  have hcore : ((1 : Module.End ℝ E) - B) * P * (1 + B)
      + ((1 : Module.End ℝ E) + B) * P * (1 - B)
      = (P - B * P * B) + (P - B * P * B) := by noncomm_ring
  simp only [outcomePart_true_eq, outcomePart_false_eq, smul_mul_assoc, mul_smul_comm, smul_smul,
    ← smul_add]
  rw [hcore, ← two_smul ℝ, smul_smul]
  congr 1
  norm_num

lemma outcomePart_sub_conj (A B : Module.End ℝ E) (hBB : B * B = 1) (b : Bool) :
    outcomePart b A - B * outcomePart b A * B
      = (- sgnR b * (2:ℝ)⁻¹) • (B * (A * B - B * A)) := by
  have hBAB : B * (A * B - B * A) = B * A * B - A := by
    have h : B * (B * A) = A := by rw [← mul_assoc, hBB, one_mul]
    rw [mul_sub, h, mul_assoc]
  have hexp : B * ((1 : Module.End ℝ E) + sgnR b • A) * B
      = (1 : Module.End ℝ E) + sgnR b • (B * A * B) := by
    rw [mul_add, mul_one, mul_smul_comm, add_mul, hBB, smul_mul_assoc]
  have hconj : B * outcomePart b A * B
      = (2:ℝ)⁻¹ • ((1 : Module.End ℝ E) + sgnR b • (B * A * B)) := by
    rw [outcomePart, mul_smul_comm, smul_mul_assoc, hexp]
  have hin : ((1 : Module.End ℝ E) + sgnR b • A)
        - ((1 : Module.End ℝ E) + sgnR b • (B * A * B))
      = (- sgnR b) • (B * A * B - A) := by
    rw [neg_smul, smul_sub, neg_sub]
    abel
  rw [hconj, outcomePart, ← smul_sub, hin, hBAB, smul_smul]
  congr 1
  ring

theorem overlap_zero_of_first_outcome_differs {A B : Module.End ℝ E}
    (hA : A.IsSymmetric) (hAA : A * A = 1) {b b' : Bool} (hbb : b ≠ b') (c c' : Bool) (ψ : E) :
    inner ℝ ((outcomePart b A * outcomePart c B) ψ)
      ((outcomePart b' A * outcomePart c' B) ψ) = (0:ℝ) := by
  have hzero : outcomePart b' A * outcomePart b A = 0 :=
    outcomePart_mul_ne hAA (Ne.symm hbb)
  have hstep : inner ℝ ((outcomePart b A * outcomePart c B) ψ)
      ((outcomePart b' A * outcomePart c' B) ψ)
      = inner ℝ ((outcomePart b' A * outcomePart b A) (outcomePart c B ψ))
          (outcomePart c' B ψ) := by
    rw [end_mul_apply, end_mul_apply, end_mul_apply]
    exact (outcomePart_isSymmetric b' hA _ _).symm
  rw [hstep, hzero]
  simp

theorem price_of_disturbance {A B : Module.End ℝ E}
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) (hAA : A * A = 1) (hBB : B * B = 1)
    (b : Bool) {c c' : Bool} (hcc : c ≠ c') (ψ : E) :
    inner ℝ ((outcomePart b A * outcomePart c B) ψ)
        ((outcomePart b A * outcomePart c' B) ψ)
      = - sgnR b * inner ℝ ((B * (A * B - B * A)) ψ) ψ / 8 := by
  have hPsym : (outcomePart b A).IsSymmetric := outcomePart_isSymmetric b hA
  have hQsym : ∀ d : Bool, (outcomePart d B).IsSymmetric := fun d => outcomePart_isSymmetric d hB
  have hPP : ∀ x : E, outcomePart b A (outcomePart b A x) = outcomePart b A x := by
    intro x
    have h := LinearMap.congr_fun (outcomePart_idem hAA b) x
    rwa [end_mul_apply] at h

  have hshift : ∀ d e : Bool,
      inner ℝ ((outcomePart b A * outcomePart d B) ψ) ((outcomePart b A * outcomePart e B) ψ)
        = inner ℝ ((outcomePart e B * outcomePart b A * outcomePart d B) ψ) ψ := by
    intro d e
    calc inner ℝ ((outcomePart b A * outcomePart d B) ψ)
            ((outcomePart b A * outcomePart e B) ψ)
        = inner ℝ (outcomePart b A (outcomePart d B ψ))
            (outcomePart b A (outcomePart e B ψ)) := by
          rw [end_mul_apply, end_mul_apply]
      _ = inner ℝ (outcomePart b A (outcomePart b A (outcomePart d B ψ)))
            (outcomePart e B ψ) :=
          (hPsym (outcomePart b A (outcomePart d B ψ)) (outcomePart e B ψ)).symm
      _ = inner ℝ (outcomePart b A (outcomePart d B ψ)) (outcomePart e B ψ) := by
          rw [hPP]
      _ = inner ℝ (outcomePart e B (outcomePart b A (outcomePart d B ψ))) ψ :=
          (hQsym e (outcomePart b A (outcomePart d B ψ)) ψ).symm
      _ = inner ℝ ((outcomePart e B * outcomePart b A * outcomePart d B) ψ) ψ := by
          rw [end_mul_apply, end_mul_apply]

  have hswap : ∀ d e : Bool,
      inner ℝ ((outcomePart e B * outcomePart b A * outcomePart d B) ψ) ψ
        = inner ℝ ((outcomePart d B * outcomePart b A * outcomePart e B) ψ) ψ := by
    intro d e
    calc inner ℝ ((outcomePart e B * outcomePart b A * outcomePart d B) ψ) ψ
        = inner ℝ (outcomePart e B (outcomePart b A (outcomePart d B ψ))) ψ := by
          rw [end_mul_apply, end_mul_apply]
      _ = inner ℝ (outcomePart b A (outcomePart d B ψ)) (outcomePart e B ψ) :=
          hQsym e _ _
      _ = inner ℝ (outcomePart d B ψ) (outcomePart b A (outcomePart e B ψ)) := hPsym _ _
      _ = inner ℝ (outcomePart d B (outcomePart b A (outcomePart e B ψ))) ψ :=
          (hQsym d ψ (outcomePart b A (outcomePart e B ψ))).trans (real_inner_comm _ _)
      _ = inner ℝ ((outcomePart d B * outcomePart b A * outcomePart e B) ψ) ψ := by
          rw [end_mul_apply, end_mul_apply]
  have hsand : outcomePart false B * outcomePart b A * outcomePart true B
      + outcomePart true B * outcomePart b A * outcomePart false B
      = ((2:ℝ)⁻¹ * (- sgnR b * (2:ℝ)⁻¹)) • (B * (A * B - B * A)) := by
    rw [sandwich_sum B (outcomePart b A), outcomePart_sub_conj A B hBB b, smul_smul]
  have hsand' : outcomePart true B * outcomePart b A * outcomePart false B
      + outcomePart false B * outcomePart b A * outcomePart true B
      = ((2:ℝ)⁻¹ * (- sgnR b * (2:ℝ)⁻¹)) • (B * (A * B - B * A)) := by
    rw [add_comm]; exact hsand
  have hinner : ∀ T S : Module.End ℝ E, ∀ k : ℝ,
      T + S = k • (B * (A * B - B * A)) →
      inner ℝ (T ψ) ψ + inner ℝ (S ψ) ψ = k * inner ℝ ((B * (A * B - B * A)) ψ) ψ := by
    intro T S k h
    have hcong := congrArg (fun R : Module.End ℝ E => (inner ℝ (R ψ) ψ : ℝ)) h
    simpa [LinearMap.add_apply, LinearMap.smul_apply, inner_add_left, real_inner_smul_left]
      using hcong
  have hkey : inner ℝ ((outcomePart c' B * outcomePart b A * outcomePart c B) ψ) ψ
      + inner ℝ ((outcomePart c B * outcomePart b A * outcomePart c' B) ψ) ψ
      = ((2:ℝ)⁻¹ * (- sgnR b * (2:ℝ)⁻¹)) * inner ℝ ((B * (A * B - B * A)) ψ) ψ := by
    cases c <;> cases c'
    · exact absurd rfl hcc
    · exact hinner _ _ _ hsand'
    · exact hinner _ _ _ hsand
    · exact absurd rfl hcc
  rw [← hswap c c'] at hkey
  rw [hshift c c']
  linear_combination hkey / 2

theorem price_zero_of_comm {A B : Module.End ℝ E}
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) (hAA : A * A = 1) (hBB : B * B = 1)
    (hcomm : A * B = B * A) (b : Bool) {c c' : Bool} (hcc : c ≠ c') (ψ : E) :
    inner ℝ ((outcomePart b A * outcomePart c B) ψ)
        ((outcomePart b A * outcomePart c' B) ψ) = 0 := by
  have hzero : A * B - B * A = 0 := sub_eq_zero.mpr hcomm
  rw [price_of_disturbance hA hB hAA hBB b hcc ψ, hzero, mul_zero]
  simp

theorem readingPart_two (A B : Module.End ℝ E) (s : Fin 2 → Bool) :
    readingPart 2 ![A, B] s = outcomePart (s 0) A * outcomePart (s 1) B := by
  simp [readingPart]

theorem price_of_disturbance_reading {A B : Module.End ℝ E}
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) (hAA : A * A = 1) (hBB : B * B = 1)
    (s t : Fin 2 → Bool) (h0 : s 0 = t 0) (h1 : s 1 ≠ t 1) (ψ : E) :
    inner ℝ (readingPart 2 ![A, B] s ψ) (readingPart 2 ![A, B] t ψ)
      = - sgnR (s 0) * inner ℝ ((B * (A * B - B * A)) ψ) ψ / 8 := by
  rw [readingPart_two, readingPart_two, ← h0]
  exact price_of_disturbance hA hB hAA hBB (s 0) h1 ψ

lemma norm_apply_eq {A : Module.End ℝ E} (hA : A.IsSymmetric) (hAA : A * A = 1) (x : E) :
    ‖A x‖ = ‖x‖ := by
  have hAAx : A (A x) = x := by
    have h := LinearMap.congr_fun hAA x
    rwa [end_mul_apply, end_one_apply] at h
  have h1 : (inner ℝ (A x) (A x) : ℝ) = inner ℝ x x := by
    rw [hA x (A x), hAAx]
  have h2 : ‖A x‖ * ‖A x‖ = ‖x‖ * ‖x‖ := by
    rw [← real_inner_self_eq_norm_mul_norm, ← real_inner_self_eq_norm_mul_norm, h1]
  have h3 : (‖A x‖ - ‖x‖) * (‖A x‖ + ‖x‖) = 0 := by linear_combination h2
  rcases mul_eq_zero.mp h3 with h | h
  · linarith
  · have hx : ‖x‖ = 0 := by
      have := norm_nonneg (A x); have := norm_nonneg x; linarith
    have hAx : ‖A x‖ = 0 := by
      have := norm_nonneg (A x); have := norm_nonneg x; linarith
    rw [hx, hAx]

lemma abs_inner_commutator_le {A B : Module.End ℝ E}
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) (hAA : A * A = 1) (hBB : B * B = 1) (ψ : E) :
    |inner ℝ ((B * (A * B - B * A)) ψ) ψ| ≤ 2 * ‖ψ‖ ^ 2 := by
  have hcomm : B * (A * B - B * A) = B * A * B - A := by
    have h : B * (B * A) = A := by rw [← mul_assoc, hBB, one_mul]
    rw [mul_sub, h, mul_assoc]
  have hsplit : inner ℝ ((B * (A * B - B * A)) ψ) ψ
      = inner ℝ ((B * A * B) ψ) ψ - inner ℝ (A ψ) ψ := by
    rw [hcomm, LinearMap.sub_apply, inner_sub_left]
  have h1 : |inner ℝ ((B * A * B) ψ) ψ| ≤ ‖ψ‖ ^ 2 := by
    have hnorm : ‖(B * A * B) ψ‖ = ‖ψ‖ := by
      rw [end_mul_apply, end_mul_apply, norm_apply_eq hB hBB, norm_apply_eq hA hAA,
        norm_apply_eq hB hBB]
    calc |inner ℝ ((B * A * B) ψ) ψ| ≤ ‖(B * A * B) ψ‖ * ‖ψ‖ := abs_real_inner_le_norm _ _
      _ = ‖ψ‖ ^ 2 := by rw [hnorm, sq]
  have h2 : |inner ℝ (A ψ) ψ| ≤ ‖ψ‖ ^ 2 := by
    calc |inner ℝ (A ψ) ψ| ≤ ‖A ψ‖ * ‖ψ‖ := abs_real_inner_le_norm _ _
      _ = ‖ψ‖ ^ 2 := by rw [norm_apply_eq hA hAA, sq]
  have h1' := abs_le.mp h1
  have h2' := abs_le.mp h2
  rw [hsplit, abs_le]
  constructor <;> linarith [h1'.1, h1'.2, h2'.1, h2'.2]

theorem abs_overlap_le_quarter {A B : Module.End ℝ E}
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) (hAA : A * A = 1) (hBB : B * B = 1)
    (b : Bool) {c c' : Bool} (hcc : c ≠ c') (ψ : E) :
    |inner ℝ ((outcomePart b A * outcomePart c B) ψ)
        ((outcomePart b A * outcomePart c' B) ψ)| ≤ ‖ψ‖ ^ 2 / 4 := by
  have hbound := abs_inner_commutator_le hA hB hAA hBB ψ
  have hsgn : |(- sgnR b : ℝ)| = 1 := by cases b <;> norm_num [sgnR]
  have h8 : |(8:ℝ)| = 8 := abs_of_nonneg (by norm_num)
  rw [price_of_disturbance hA hB hAA hBB b hcc ψ, abs_div, abs_mul, hsgn, one_mul, h8]
  linarith

theorem price_of_anticomm {A B : Module.End ℝ E}
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) (hAA : A * A = 1) (hBB : B * B = 1)
    (hanti : A * B = -(B * A)) (b : Bool) {c c' : Bool} (hcc : c ≠ c') (ψ : E) :
    inner ℝ ((outcomePart b A * outcomePart c B) ψ)
        ((outcomePart b A * outcomePart c' B) ψ)
      = sgnR b * inner ℝ (A ψ) ψ / 4 := by
  have hBAB : B * A * B = -A := by
    have hswap : B * A = -(A * B) := by rw [hanti, neg_neg]
    calc B * A * B = -(A * B) * B := by rw [hswap]
      _ = -(A * (B * B)) := by rw [neg_mul, mul_assoc]
      _ = -A := by rw [hBB, mul_one]
  have hcomm : B * (A * B - B * A) = -A + -A := by
    have h : B * (B * A) = A := by rw [← mul_assoc, hBB, one_mul]
    rw [mul_sub, h, ← mul_assoc, hBAB]
    abel
  have hform : (inner ℝ ((B * (A * B - B * A)) ψ) ψ : ℝ) = -2 * inner ℝ (A ψ) ψ := by
    rw [hcomm]
    simp only [LinearMap.add_apply, LinearMap.neg_apply, inner_add_left, inner_neg_left]
    ring
  rw [price_of_disturbance hA hB hAA hBB b hcc ψ, hform]
  ring

theorem overlap_eq_quarter_of_anticomm {A B : Module.End ℝ E}
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) (hAA : A * A = 1) (hBB : B * B = 1)
    (hanti : A * B = -(B * A)) {b : Bool} {c c' : Bool} (hcc : c ≠ c')
    (ψ : E) (hψ : ‖ψ‖ = 1) (heig : A ψ = sgnR b • ψ) :
    inner ℝ ((outcomePart b A * outcomePart c B) ψ)
        ((outcomePart b A * outcomePart c' B) ψ) = 1/4 := by
  have hAform : (inner ℝ (A ψ) ψ : ℝ) = sgnR b := by
    rw [heig, real_inner_smul_left, real_inner_self_eq_norm_mul_norm, hψ]
    ring
  rw [price_of_anticomm hA hB hAA hBB hanti b hcc ψ, hAform]
  linear_combination (sgnR_mul_self b) / 4

lemma decoyActs_zero : decoyActs 0 = diagAct readFirst := by
  simp [decoyActs]

lemma decoyActs_one : decoyActs 1 = permAct swap01 := by
  simp [decoyActs]

lemma decoy_A_state : decoyActs 0 decoyState = decoyState := by
  ext p
  rw [decoyActs_zero, diagAct_apply, decoyState_apply]
  fin_cases p <;> simp [readFirst, sgnR]

lemma decoy_B_state : decoyActs 1 decoyState = EuclideanSpace.single 1 (1:ℝ) := by
  ext p
  rw [decoyActs_one, permAct_apply, decoyState_apply]
  fin_cases p <;> simp [swap01, EuclideanSpace.single_apply]

lemma decoy_AB_state :
    (decoyActs 0 * decoyActs 1) decoyState = - EuclideanSpace.single 1 (1:ℝ) := by
  rw [end_mul_apply, decoy_B_state]
  ext p
  rw [decoyActs_zero, diagAct_apply]
  fin_cases p <;> simp [readFirst, sgnR, EuclideanSpace.single_apply]

lemma decoy_BA_state :
    (decoyActs 1 * decoyActs 0) decoyState = EuclideanSpace.single 1 (1:ℝ) := by
  rw [end_mul_apply, decoy_A_state, decoy_B_state]

lemma decoy_commutator_state :
    (decoyActs 1 * (decoyActs 0 * decoyActs 1 - decoyActs 1 * decoyActs 0)) decoyState
      = (-2:ℝ) • decoyState := by
  have hdiff : (decoyActs 0 * decoyActs 1 - decoyActs 1 * decoyActs 0) decoyState
      = (-2:ℝ) • EuclideanSpace.single 1 (1:ℝ) := by
    rw [LinearMap.sub_apply, decoy_AB_state, decoy_BA_state]
    ext p
    fin_cases p <;> simp [EuclideanSpace.single_apply] <;> norm_num
  have hB : decoyActs 1 (EuclideanSpace.single 1 (1:ℝ)) = decoyState := by
    ext p
    rw [decoyActs_one, permAct_apply]
    fin_cases p <;> simp [swap01, decoyState, EuclideanSpace.single_apply]
  rw [end_mul_apply, hdiff, map_smul, hB]

lemma decoy_inner_commutator :
    inner ℝ ((decoyActs 1 * (decoyActs 0 * decoyActs 1 - decoyActs 1 * decoyActs 0))
        decoyState) decoyState = (-2:ℝ) := by
  rw [decoy_commutator_state, real_inner_smul_left, real_inner_self_eq_norm_sq,
    decoyState_norm]
  ring

theorem price_recovers_decoy :
    inner ℝ ((outcomePart true (decoyActs 0) * outcomePart true (decoyActs 1)) decoyState)
        ((outcomePart true (decoyActs 0) * outcomePart false (decoyActs 1)) decoyState)
      = 1/4 := by
  rw [price_of_disturbance (decoyActs_isSymmetric 0) (decoyActs_isSymmetric 1)
    (decoyActs_mul_self 0) (decoyActs_mul_self 1) true (by decide : true ≠ false)
    decoyState, decoy_inner_commutator]
  norm_num [sgnR]

end PriceOfDisturbance
end Foundation
end RecognitionPhysics.Derivation
