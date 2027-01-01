import RecognitionPhysics.Derivation.Foundation.NativeReactivatedHilbertLift

namespace RecognitionPhysics.Derivation.Foundation.NativeReactivatedHilbertEnergy

open Matrix NativeReactivatedHilbertLift
open scoped BigOperators ComplexOrder

noncomputable section

variable {n H : Type*} [Fintype n] [DecidableEq n]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def energy (A : Matrix n n ℂ) (x : n → H) : ℝ :=
  (∑ i, inner ℂ (x i) (∑ j, A i j • x j)).re

theorem energy_sub (A B : Matrix n n ℂ) (x : n → H) :
    energy (A - B) x = energy A x - energy B x := by
  simp only [energy, Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib,
    inner_sub_right, Complex.sub_re]

theorem energy_real_smul (c : ℝ) (A : Matrix n n ℂ) (x : n → H) :
    energy ((c : ℂ) • A) x = c * energy A x := by
  simp only [energy, Matrix.smul_apply, smul_eq_mul, SemigroupAction.mul_smul,
    ← Finset.smul_sum, inner_smul_right, ← Finset.mul_sum,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

theorem energy_one (x : n → H) :
    energy (1 : Matrix n n ℂ) x = ∑ i, ‖x i‖ ^ 2 := by
  simp only [energy, Matrix.one_apply, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ => inner_self_eq_norm_sq (𝕜 := ℂ) (x i)

theorem energy_projector (P : Matrix n n ℂ) (hP : Pᴴ = P)
    (hP2 : P * P = P) (x : n → H) :
    energy P x = ∑ i, ‖∑ j, P i j • x j‖ ^ 2 := by
  have h := gram_quadratic_re_eq_sum_norm_sq P x
  rw [hP, hP2] at h
  exact h

theorem gap_controls_complement (K P : Matrix n n ℂ)
    (hP : Pᴴ = P) (hP2 : P * P = P) (E gap : ℝ)
    (hgap : (K - (E : ℂ) • (1 : Matrix n n ℂ) -
      (gap : ℂ) • ((1 : Matrix n n ℂ) - P)).PosSemidef)
    (x : n → H) :
    gap * (∑ i, ‖∑ j, ((1 : Matrix n n ℂ) - P) i j • x j‖ ^ 2) ≤
      energy K x - E * ∑ i, ‖x i‖ ^ 2 := by
  have hc : ((1 : Matrix n n ℂ) - P)ᴴ = 1 - P := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP]
  have hc2 : ((1 : Matrix n n ℂ) - P) * (1 - P) = 1 - P := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
      Matrix.mul_one, hP2]
    abel
  have h := posSemidef_hilbert_quadratic_nonneg hgap x
  change 0 ≤ energy _ x at h
  rw [energy_sub, energy_sub, energy_real_smul, energy_real_smul,
    energy_one, energy_projector _ hc hc2] at h
  linarith

end
end RecognitionPhysics.Derivation.Foundation.NativeReactivatedHilbertEnergy
