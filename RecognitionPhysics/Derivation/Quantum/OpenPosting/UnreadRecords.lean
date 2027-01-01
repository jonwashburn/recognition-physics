import Mathlib
import RecognitionPhysics.Derivation.Quantum.OpenPosting.PairReads

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Quantum.OpenPosting

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

variable {A E : Type*} [Fintype A] [Fintype E] [DecidableEq A] [DecidableEq E]

def readOf (d : A → E → ℂ) : Matrix A A ℂ := fun a a' => ∑ e, d a e * star (d a' e)

theorem readOf_eq_mul (d : A → E → ℂ) : readOf d = Matrix.of d * (Matrix.of d)ᴴ := by
  ext a a'
  simp [readOf, Matrix.mul_apply, Matrix.conjTranspose_apply]

theorem readOf_posSemidef (d : A → E → ℂ) : (readOf d).PosSemidef := by
  rw [readOf_eq_mul]
  exact Matrix.posSemidef_self_mul_conjTranspose _

theorem readOf_isHermitian (d : A → E → ℂ) : (readOf d).IsHermitian := (readOf_posSemidef d).1

theorem readOf_diag (d : A → E → ℂ) (a : A) : readOf d a a = ((∑ e, Complex.normSq (d a e) : ℝ) : ℂ) := by
  simp only [readOf]
  push_cast
  refine Finset.sum_congr rfl (fun e _ => ?_)
  rw [Complex.star_def, Complex.mul_conj]

def reportRead (ψ : A × E → ℂ) (M : Matrix A A ℂ) : ℂ :=
  star ψ ⬝ᵥ ((M ⊗ₖ (1 : Matrix E E ℂ)) *ᵥ ψ)

theorem kron_one_mulVec (ψ : A × E → ℂ) (M : Matrix A A ℂ) (a : A) (e : E) :
    ((M ⊗ₖ (1 : Matrix E E ℂ)) *ᵥ ψ) (a, e) = ∑ a', M a a' * ψ (a', e) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply]
  refine Finset.sum_congr rfl (fun a' _ => ?_)
  simp [mul_ite, ite_mul, Finset.sum_ite_eq]

theorem report_reads_readOf (ψ : A × E → ℂ) (M : Matrix A A ℂ) :
    reportRead ψ M = Matrix.trace (M * readOf (fun a e => ψ (a, e))) := by
  unfold reportRead
  simp only [dotProduct, Fintype.sum_prod_type, kron_one_mulVec, Pi.star_apply, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, readOf, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a' _ => ?_)
  refine Finset.sum_congr rfl (fun e _ => ?_)
  ring

theorem same_readOf_same_reads (ψ φ : A × E → ℂ) (h : readOf (fun a e => ψ (a, e)) = readOf (fun a e => φ (a, e)))
    (M : Matrix A A ℂ) : reportRead ψ M = reportRead φ M := by
  rw [report_reads_readOf, report_reads_readOf, h]

theorem readOf_one_posting_iff_factors (d : A → E → ℂ) :
    (∃ c : A → ℂ, ∀ a a', readOf d a a' = c a * star (c a')) ↔
      ∃ (c : A → ℂ) (f : E → ℂ), ∀ a e, d a e = c a * f e := by
  constructor
  · rintro ⟨c, hc⟩
    by_cases h0 : ∀ a, c a = 0
    · refine ⟨fun _ => 0, fun _ => 0, fun a e => ?_⟩
      have hd := readOf_diag d a
      rw [hc a a, h0 a, zero_mul] at hd
      have hs : ∑ e, Complex.normSq (d a e) = 0 := by exact_mod_cast hd.symm
      have he := (Finset.sum_eq_zero_iff_of_nonneg (fun e _ => Complex.normSq_nonneg (d a e))).mp hs e
        (Finset.mem_univ e)
      rw [Complex.normSq_eq_zero.mp he, zero_mul]
    · push_neg at h0
      obtain ⟨a₀, ha₀⟩ := h0
      refine ⟨c, fun e => d a₀ e / c a₀, fun a e => ?_⟩
      let w : E → ℂ := fun e => c a₀ * d a e - c a * d a₀ e
      have expand : ∑ e, w e * star (w e) =
          c a₀ * star (c a₀) * readOf d a a - c a₀ * star (c a) * readOf d a a₀
            - c a * star (c a₀) * readOf d a₀ a + c a * star (c a) * readOf d a₀ a₀ := by
        simp only [readOf, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun e _ => ?_)
        simp only [w, star_sub, star_mul']
        ring
      have hsum : ∑ e, w e * star (w e) = 0 := by
        rw [expand, hc a a, hc a a₀, hc a₀ a, hc a₀ a₀]
        ring
      have hreal : ∑ e, Complex.normSq (w e) = 0 := by
        have : ((∑ e, Complex.normSq (w e) : ℝ) : ℂ) = 0 := by
          rw [← hsum]
          push_cast
          refine Finset.sum_congr rfl (fun e _ => ?_)
          rw [Complex.star_def, Complex.mul_conj]
        exact_mod_cast this
      have hw : w e = 0 := Complex.normSq_eq_zero.mp
        ((Finset.sum_eq_zero_iff_of_nonneg (fun e _ => Complex.normSq_nonneg (w e))).mp hreal e (Finset.mem_univ e))
      have hw' : c a₀ * d a e = c a * d a₀ e := sub_eq_zero.mp hw
      field_simp
      linear_combination hw'
  · rintro ⟨c, f, h⟩
    refine ⟨fun a => c a * ((Real.sqrt (∑ e, Complex.normSq (f e)) : ℝ) : ℂ), fun a a' => ?_⟩
    have hS : (0 : ℝ) ≤ ∑ e, Complex.normSq (f e) := Finset.sum_nonneg (fun e _ => Complex.normSq_nonneg (f e))
    have hsq : ((Real.sqrt (∑ e, Complex.normSq (f e)) : ℝ) : ℂ) * ((Real.sqrt (∑ e, Complex.normSq (f e)) : ℝ) : ℂ) =
        ((∑ e, Complex.normSq (f e) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hS]
    have hf : ∑ e, f e * star (f e) = ((∑ e, Complex.normSq (f e) : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl (fun e _ => ?_)
      rw [Complex.star_def, Complex.mul_conj]
    simp only [readOf, h, star_mul']
    rw [show (∑ e, c a * f e * (star (c a') * star (f e))) = c a * star (c a') * ∑ e, f e * star (f e) by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun e _ => ?_)
      ring]
    rw [hf, ← hsq, Complex.star_def, Complex.conj_ofReal]
    ring

theorem no_unread_record_factors [Unique E] (d : A → E → ℂ) : ∃ (c : A → ℂ) (f : E → ℂ), ∀ a e, d a e = c a * f e :=
  ⟨fun a => d a default, fun _ => 1, fun a e => by rw [Subsingleton.elim e default, mul_one]⟩

theorem unread_records_can_carry_nothing (u : A → ℂ) :
    ∃ c : A → ℂ, ∀ a a', readOf (fun a (_ : Fin 2) => u a) a a' = c a * star (c a') :=
  (readOf_one_posting_iff_factors (fun a (_ : Fin 2) => u a)).mpr ⟨u, fun _ => 1, fun a e => by rw [mul_one]⟩

def pairHalf : Fin 2 → Fin 2 → ℂ := fun a e => if a = e then 1 else 0

theorem pair_half_not_one_posting : ¬ ∃ c : Fin 2 → ℂ, ∀ a a', readOf pairHalf a a' = c a * star (c a') := by
  rw [readOf_one_posting_iff_factors]
  rintro ⟨c, f, h⟩
  have h00 := h 0 0
  have h01 := h 0 1
  have h11 := h 1 1
  simp only [pairHalf, if_true, show ((0 : Fin 2) = 1) = False by decide, if_false] at h00 h01 h11
  have hc0 : c 0 ≠ 0 := by
    intro hc
    rw [hc, zero_mul] at h00
    exact one_ne_zero h00
  have hf1 : f 1 = 0 := by
    rcases mul_eq_zero.mp h01.symm with h | h
    · exact absurd h hc0
    · exact h
  rw [hf1, mul_zero] at h11
  exact one_ne_zero h11

theorem product_is_one_posting (u : A → ℂ) (v : E → ℂ) :
    ∃ c : A → ℂ, ∀ a a', readOf (fun a e => u a * v e) a a' = c a * star (c a') :=
  (readOf_one_posting_iff_factors _).mpr ⟨u, v, fun _ _ => rfl⟩

end

end RecognitionPhysics.Derivation.Quantum.OpenPosting
