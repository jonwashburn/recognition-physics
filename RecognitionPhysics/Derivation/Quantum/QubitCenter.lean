import RecognitionPhysics.Derivation.Quantum.QubitSignal

/-!
# Centering two binary effects

The sum of the two centered observable squares need not bound the
square of the combined matrix. Reflect both centers and reverse the
second sign. The mixed terms then cancel exactly.
-/

namespace RecognitionPhysics.Derivation.Quantum.QubitPointwise.WeakSignal

open RecognitionPhysics.Consciousness.KrausScalarGramRecovery
open RecognitionPhysics.Consciousness.FiniteDecisionRecovery
open RecognitionPhysics.Consciousness.FiniteRecoveryChannel
open RecognitionPhysics.Consciousness.SharpDecisionRecovery
open RecognitionPhysics.Consciousness.CalibratedDecisionRecovery
open RecognitionPhysics.Consciousness.SupremumDecisionRecovery
open RecognitionPhysics.Consciousness.FiniteDecisionRecoveryExamples
open SharpCriterion SharpRate QubitConstant Matrix Reflection
open scoped Kronecker ComplexOrder MatrixOrder

noncomputable section

variable {O : Type} [Fintype O] [DecidableEq O]

def shift (F : Matrix O O ℂ) (a : ℝ) := F - a • (1 : Matrix O O ℂ)

def both (F G : Matrix O O ℂ) : Matrix (Fin 2 × O) (Fin 2 × O) ℂ :=
  qubitZ ⊗ₖ F + qubitX ⊗ₖ G

omit [Fintype O] in
theorem shift_hermitian {F : Matrix O O ℂ} (hf : IsBinaryEffect F) (a : ℝ) :
    (shift F a).IsHermitian := by
  simp [shift,Matrix.IsHermitian, hf.1.isHermitian.eq]

omit [Fintype O] [DecidableEq O] in
theorem both_hermitian {F G : Matrix O O ℂ} (hf : F.IsHermitian) (hg : G.IsHermitian) :
    (both F G).IsHermitian := by
  have hz : qubitZᴴ = qubitZ := (qubitTests_hermitian false).eq
  have hx : qubitXᴴ = qubitX := (qubitTests_hermitian true).eq
  simp only [Matrix.IsHermitian, both, conjTranspose_add, conjTranspose_kronecker,
    hz, hx, hf.eq, hg.eq]

theorem shift_bound {F : Matrix O O ℂ} (hf : IsBinaryEffect F) {a : ℝ}
    (ha : 0 ≤ a) (hu : a ≤ 1) :
    (1 - (shift F a * shift F a + shift F (1-a) * shift F (1-a))).PosSemidef := by
  let U := CFC.sqrt F
  have hh : U.PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hs : U * U = F := CFC.sqrt_mul_sqrt_self _ (nonneg_iff_posSemidef.mpr hf.1)
  have hp := hf.2.mul_mul_conjTranspose_same U
  rw [hh.isHermitian.eq, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hs,
    show U * F * U = F * F from by simp only [← hs, Matrix.mul_assoc]] at hp
  convert (hp.add hp).add ((PosSemidef.one : (1 : Matrix O O ℂ).PosSemidef).smul
    (show 0 ≤ 2*a*(1-a) by exact mul_nonneg (by positivity) (sub_nonneg.mpr hu))) using 1
  simp only [shift, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one]
  module

omit [DecidableEq O] in
theorem both_square (F G : Matrix O O ℂ) :
    both F G * both F G = (1 : Q) ⊗ₖ (F*F + G*G) +
      (qubitZ * qubitX) ⊗ₖ (F*G - G*F) := by
  have hz : qubitZ * qubitZ = 1 := qubitTests_involution false
  have hx : qubitX * qubitX = 1 := qubitTests_involution true
  have he : qubitX * qubitZ = -(qubitZ * qubitX) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [qubitX,qubitZ,Matrix.mul_apply,Fin.sum_univ_two]
  simp only [both, Matrix.mul_add, Matrix.add_mul, ← mul_kronecker_mul, hz, hx, he]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, kroneckerMap_apply]
  ring

theorem both_sum (F G : Matrix O O ℂ) (a b : ℝ) :
    let D := both (shift F a) (shift G b)
    let E := both (shift F (1-a)) (-(shift G (1-b)))
    D * D + E * E = (1 : Q) ⊗ₖ
      ((shift F a * shift F a + shift F (1-a) * shift F (1-a)) +
      (shift G b * shift G b + shift G (1-b) * shift G (1-b))) := by
  have hc : shift F (1-a) * (-shift G (1-b)) - (-shift G (1-b)) * shift F (1-a) =
      -(shift F a * shift G b - shift G b * shift F a) := by
    simp only [shift, Matrix.neg_mul, Matrix.mul_neg, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
    module
  dsimp only
  rw [both_square, both_square, hc, neg_mul_neg]
  ext i j
  simp only [Matrix.add_apply, Matrix.neg_apply, kroneckerMap_apply]
  ring


def chart (F G : Matrix O O ℂ) (a b : ℝ) :=
  (1/2:ℝ) • (1 + cosine • both (shift F a) (shift G b))

theorem positive_chart {F G : Matrix O O ℂ} (hf : IsBinaryEffect F)
    (hg : IsBinaryEffect G) {a b : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hb : 0 ≤ b) (hb' : b ≤ 1) : (chart F G a b).PosSemidef := by
  let D := both (shift F a) (shift G b)
  let E := both (shift F (1-a)) (-(shift G (1-b)))
  have hd : Dᴴ = D := (both_hermitian (shift_hermitian hf a) (shift_hermitian hg b)).eq
  have he : Eᴴ = E := (both_hermitian (shift_hermitian hf (1-a))
    (shift_hermitian hg (1-b)).neg).eq
  have hs : (1 + 1 - (D * D + E * E)).PosSemidef := by
    have hp := (PosSemidef.one (n := Fin 2) (R := ℂ)).kronecker
      ((shift_bound hf ha ha').add (shift_bound hg hb hb'))
    rw [show D*D + E*E = _ from both_sum F G a b]
    convert hp using 1
    rw [← one_kronecker_one (α := ℂ) (m := Fin 2) (n := O)]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, kroneckerMap_apply]
    ring
  have hh := (posSemidef_conjTranspose_mul_self (1 + cosine • D)).add
    ((hs.add (posSemidef_conjTranspose_mul_self E)).smul
      (show (0:ℝ) ≤ 1/2 by norm_num))
  rw [he, conjTranspose_add, conjTranspose_one, conjTranspose_smul, star_trivial, hd,
    Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul, cosine_sq] at hh
  convert hh.smul (show (0:ℝ) ≤ 1/4 by norm_num) using 1
  change (1/2:ℝ) • (1 + cosine • D) = _
  module

end
end RecognitionPhysics.Derivation.Quantum.QubitPointwise.WeakSignal
