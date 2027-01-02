import RecognitionPhysics.Derivation.Quantum.QubitSix

/-!
# Compression of the test and obstruction into six qubit blocks
-/

namespace RecognitionPhysics.Derivation.Quantum.QubitPointwise.FullRange

open RecognitionPhysics.Consciousness.KrausScalarGramRecovery
open RecognitionPhysics.Consciousness.FiniteDecisionRecovery
open RecognitionPhysics.Consciousness.FiniteRecoveryChannel
open RecognitionPhysics.Consciousness.SharpDecisionRecovery
open RecognitionPhysics.Consciousness.CalibratedDecisionRecovery
open RecognitionPhysics.Consciousness.SupremumDecisionRecovery
open RecognitionPhysics.Consciousness.FiniteDecisionRecoveryExamples
open SharpCriterion SharpRate QubitConstant Matrix Reflection Minimax Curvature
open scoped Kronecker ComplexOrder MatrixOrder

noncomputable section

variable {A B O : Type} [Fintype A] [Fintype B] [Fintype O] [DecidableEq O]

abbrev Block := Four → Q

def moment (L : A → Q) (F : Bool → Q) (R : Block) (T : Q) : Moments :=
  ![((budget L) 0 0).re,((budget L) 1 1).re,((budget L) 0 1).re,((budget L) 0 1).im,
    score L F,fidelity L R T]

def scale (w : ℝ) (L : A → Q) : A → Q := fun a => (Real.sqrt w : ℂ) • L a

theorem scale_budget {w : ℝ} (hw : 0 ≤ w) (L : A → Q) :
    budget (scale w L) = (w:ℂ) • budget L := by
  simp only [scale,budget,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,← sq,← Complex.ofReal_pow,
    Real.sq_sqrt hw,Finset.smul_sum]

theorem scale_score {w : ℝ} (hw : 0 ≤ w) (L : A → Q) (F : Bool → Q) :
    score (scale w L) F = w * score L F := by
  have hh (X : Q) : krausReport (scale w L) X = (w:ℂ) • krausReport L X := by
    simp only [scale,krausReport,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
      Matrix.smul_mul,Matrix.mul_smul,smul_smul,← sq,← Complex.ofReal_pow,
      Real.sq_sqrt hw,Finset.smul_sum]
  simp only [score,hh,Matrix.mul_smul,trace_smul,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  ring

theorem scale_fidelity {w : ℝ} (hw : 0 ≤ w) (L : A → Q) (R : Block) (T : Q) :
    fidelity (scale w L) R T = w * fidelity L R T := by
  have h (v : ℂ) : (star ((Real.sqrt w : ℂ) * v) * ((Real.sqrt w : ℂ) * v)).re =
      w * (star v * v).re := by
    rw [star_mul',Complex.star_def,Complex.conj_ofReal,
      mul_mul_mul_comm,← Complex.ofReal_mul,← sq,Real.sq_sqrt hw,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  simp only [fidelity,size,compose,scale,Matrix.mul_smul,Matrix.smul_mul,
    trace_smul,smul_eq_mul,h,Finset.mul_sum]

theorem scale_moment {w : ℝ} (hw : 0 ≤ w) (L : A → Q) (F : Bool → Q)
    (R : Block) (T : Q) :
    moment (scale w L) F R T = w • moment L F R T := by
  ext i
  fin_cases i <;> simp [moment,scale_budget hw,scale_score hw,scale_fidelity hw]

theorem recover_budget {J : Type} [Fintype J]
    (L : J → A → Q) (F : J → Bool → Q) (R : J → Block) (T : Q) :
    let y := ∑ j, moment (L j) (F j) (R j) T
    (∑ j, budget (L j)) = !![(y 0:ℂ),Complex.mk (y 2) (y 3);
      star (Complex.mk (y 2) (y 3)),(y 1:ℂ)] := by
  let H := ∑ j, budget (L j)
  have hh : Hᴴ = H := by
    simp only [H,budget,conjTranspose_sum,conjTranspose_mul,conjTranspose_conjTranspose]
  have hd i : ((H i i).re:ℂ) = H i i := by
    have hx : star (H i i) = H i i := congrArg (fun X : Q => X i i) hh
    rw [Complex.star_def] at hx
    exact Complex.conj_eq_iff_re.mp hx
  have he : star (H 0 1) = H 1 0 := congrArg (fun X : Q => X 1 0) hh
  intro y
  have h0 : y 0 = (H 0 0).re := by simp [H,y,moment,Matrix.sum_apply]
  have h1 : y 1 = (H 1 1).re := by simp [H,y,moment,Matrix.sum_apply]
  have h2 : Complex.mk (y 2) (y 3) = H 0 1 := by
    apply Complex.ext <;> simp [H,y,moment,Matrix.sum_apply]
  rw [h0,h1,h2,hd,hd,he]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

end
end RecognitionPhysics.Derivation.Quantum.QubitPointwise.FullRange
