import RecognitionPhysics.Derivation.Quantum.CubeUnitaryLog

noncomputable section
namespace RecognitionPhysics.Derivation.Quantum.CubeSpecialUnitaryLog
open Matrix Complex NormedSpace Unitary CubeUnitaryLog
open scoped Matrix.Norms.L2Operator
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local instance : CStarAlgebra (Matrix ι ι ℂ) where

def correctedPhase (a : ι → ℂ) (p : ι) (j : ι) : ℂ :=
  a j - if j = p then ∑ k, a k else 0

theorem correctedPhase_sum (a : ι → ℂ) (p : ι) :
    ∑ j, correctedPhase a p j = 0 := by
  simp [correctedPhase, Finset.sum_sub_distrib]

theorem correctedPhase_star (a : ι → ℂ) (p : ι)
    (ha : ∀ j, star (a j) = -a j) (j : ι) :
    star (correctedPhase a p j) = -correctedPhase a p j := by
  by_cases h : j = p
  · simp only [correctedPhase, if_pos h, star_sub, star_sum, ha,
      Finset.sum_neg_distrib]
    ring
  · simp [correctedPhase, h, ha]

theorem correctedPhase_exp (a : ι → ℂ) (p : ι)
    (ha : Complex.exp (∑ j, a j) = 1) (j : ι) :
    Complex.exp (correctedPhase a p j) = Complex.exp (a j) := by
  by_cases h : j = p
  · simp [correctedPhase, h, Complex.exp_sub, ha]
  · simp [correctedPhase, h]

theorem exp_diagonal_scalar (a : ι → ℂ) :
    NormedSpace.exp ℝ (Matrix.diagonal a) = Matrix.diagonal (fun j => Complex.exp (a j)) := by
  rw [Matrix.exp_diagonal, Pi.exp_def]
  simp only [NormedSpace.exp_eq_exp ℝ ℂ, ← Complex.exp_eq_exp_ℂ]

theorem det_exp_diagonal_scalar (a : ι → ℂ) :
    Matrix.det (NormedSpace.exp ℝ (Matrix.diagonal a)) = Complex.exp (∑ j, a j) := by
  rw [exp_diagonal_scalar, Matrix.det_diagonal, Complex.exp_sum]

theorem correctedDiagonal_trace (a : ι → ℂ) (p : ι) :
    Matrix.trace (Matrix.diagonal (correctedPhase a p)) = 0 := by
  rw [Matrix.trace_diagonal, correctedPhase_sum]

theorem correctedDiagonal_skew (a : ι → ℂ) (p : ι)
    (ha : ∀ j, star (a j) = -a j) :
    (Matrix.diagonal (correctedPhase a p))ᴴ = -Matrix.diagonal (correctedPhase a p) := by
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_neg]
  congr 1
  funext j
  exact correctedPhase_star a p ha j

theorem correctedDiagonal_exp (a : ι → ℂ) (p : ι)
    (ha : Complex.exp (∑ j, a j) = 1) :
    NormedSpace.exp ℝ (Matrix.diagonal (correctedPhase a p)) =
      NormedSpace.exp ℝ (Matrix.diagonal a) := by
  rw [exp_diagonal_scalar, exp_diagonal_scalar]
  congr 1
  funext j
  exact correctedPhase_exp a p ha j

theorem exists_traceless_skew_log [Nonempty ι] (U : Matrix ι ι ℂ)
    (hU : Uᴴ * U = 1) (hdet : Matrix.det U = 1) :
    ∃ X : Matrix ι ι ℂ, Xᴴ = -X ∧ Matrix.trace X = 0 ∧ NormedSpace.exp ℝ X = U := by
  classical
  obtain ⟨H, hH, hlog⟩ := exists_hermitian_log U hU
  let Q := hH.eigenvectorUnitary
  let Φ := Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) Q
  let a : ι → ℂ := fun j => Complex.I * (hH.eigenvalues j : ℂ)
  let p : ι := Classical.choice ‹Nonempty ι›
  have hcont : Continuous Φ := by
    change Continuous (fun B : Matrix ι ι ℂ => (Q : Matrix ι ι ℂ) * B * star (Q : Matrix ι ι ℂ))
    fun_prop
  have hexp (B : Matrix ι ι ℂ) : NormedSpace.exp ℝ (Φ B) = Φ (NormedSpace.exp ℝ B) :=
    (NormedSpace.map_exp ℝ Φ hcont B).symm
  have htrace (B : Matrix ι ι ℂ) : Matrix.trace (Φ B) = Matrix.trace B := by
    change Matrix.trace ((Q : Matrix ι ι ℂ) * B * star (Q : Matrix ι ι ℂ)) = _
    rw [Matrix.trace_mul_comm, ← mul_assoc, Unitary.coe_star_mul_self, one_mul]
  have hdetΦ (B : Matrix ι ι ℂ) : Matrix.det (Φ B) = Matrix.det B := by
    change Matrix.det ((Q : Matrix ι ι ℂ) * B * star (Q : Matrix ι ι ℂ)) = _
    rw [Matrix.det_mul, Matrix.det_mul]
    have hqq : Matrix.det (Q : Matrix ι ι ℂ) * Matrix.det (star (Q : Matrix ι ι ℂ)) = 1 := by
      rw [← Matrix.det_mul, ← Unitary.coe_star, Unitary.coe_mul_star_self, Matrix.det_one]
    calc
      Matrix.det (Q : Matrix ι ι ℂ) * Matrix.det B * Matrix.det (star (Q : Matrix ι ι ℂ)) =
          (Matrix.det (Q : Matrix ι ι ℂ) * Matrix.det (star (Q : Matrix ι ι ℂ))) * Matrix.det B := by ring
      _ = Matrix.det B := by rw [hqq, one_mul]
  have hdiag : Complex.I • H = Φ (Matrix.diagonal a) := by
    calc
      Complex.I • H = Complex.I • Φ (Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues)) := by
        exact congrArg (fun B : Matrix ι ι ℂ => Complex.I • B) hH.spectral_theorem
      _ = Φ (Complex.I • Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues)) :=
        (map_smul Φ Complex.I _).symm
      _ = Φ (Matrix.diagonal a) := by
        congr 1
        ext i j
        by_cases hij : i = j <;> simp [a, Matrix.diagonal_apply, hij]
  rw [hdiag, hexp] at hlog
  have haexp : Complex.exp (∑ j, a j) = 1 := by
    rw [← det_exp_diagonal_scalar, ← hdetΦ, hlog, hdet]
  have hastar (j : ι) : star (a j) = -a j := by
    simp [a, Complex.star_def]
  refine ⟨Φ (Matrix.diagonal (correctedPhase a p)), ?_, ?_, ?_⟩
  · change star (Φ (Matrix.diagonal (correctedPhase a p))) = _
    rw [← map_star]
    change Φ ((Matrix.diagonal (correctedPhase a p))ᴴ) = _
    rw [correctedDiagonal_skew a p hastar, map_neg]
  · rw [htrace, correctedDiagonal_trace]
  · rw [hexp, correctedDiagonal_exp a p haexp, hlog]

theorem specialUnitaryLogarithms [Nonempty ι] : SpecialUnitaryLogarithms ι :=
  exists_traceless_skew_log

end RecognitionPhysics.Derivation.Quantum.CubeSpecialUnitaryLog
