import RecognitionPhysics.Gravity.SevenGaps.GaussianCalibration

/-!
# The two matrices associated to a possibly singular quadratic phase

The zero modes contribute an orthogonal projection. On every other
mode the response inverts the eigenvalue of the scaled quadratic form.
-/

noncomputable section

namespace RecognitionPhysics.Gravity.SevenGaps.GaussianModes

open Matrix Title1QuantumGaussian

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A U : Matrix ι ι ℝ} {l : ι → ℝ}

def form (U : Matrix ι ι ℝ) (l : ι → ℝ) := U * diagonal l * Uᵀ

def zeroMode (t : ℝ) : ℝ := if t = 0 then 1 else 0

def pole (U : Matrix ι ι ℝ) (l : ι → ℝ) := form U (fun k => zeroMode (l k))

/-- Real inversion sends zero to zero. -/
def dual (U : Matrix ι ι ℝ) (l : ι → ℝ) := form U (fun k => (l k)⁻¹)

theorem form_apply (U : Matrix ι ι ℝ) (l : ι → ℝ) (i j : ι) :
    form U l i j = ∑ k, U i k * U j k * l k := by
  unfold form
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_diagonal, Matrix.transpose_apply]
  ring

theorem form_symmetric (U : Matrix ι ι ℝ) (l : ι → ℝ) :
    (form U l)ᵀ = form U l := by
  simp [form, Matrix.transpose_mul, Matrix.mul_assoc]

theorem form_diag (h : Uᵀ * U = 1) (v : ι → ℝ) : OrthoDiag (form U v) U v := by
  refine ⟨h, ?_⟩
  unfold form
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h, Matrix.one_mul, Matrix.mul_assoc, h,
    Matrix.mul_one]

theorem form_mul (h : Uᵀ * U = 1) (v w : ι → ℝ) :
    form U v * form U w = form U (fun k => v k * w k) := by
  unfold form
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, ← Matrix.mul_assoc Uᵀ, h, Matrix.one_mul,
    ← Matrix.mul_assoc, Matrix.mul_assoc U, diagonal_mul_diagonal]

theorem dual_twice (h : OrthoDiag A U l) : dual U (fun k => (l k)⁻¹) = A := by
  simpa only [dual, inv_inv, form] using h.eq.symm

theorem pole_orthogonal (h : OrthoDiag A U l) :
    (pole U l)ᵀ = pole U l ∧ pole U l * pole U l = pole U l ∧ A * pole U l = 0 := by
  refine ⟨form_symmetric _ _, ?_, ?_⟩
  · unfold pole
    rw [form_mul h.orth]
    congr 1
    funext k
    simp [zeroMode]
  · rw [show A = form U l from h.eq, pole, form_mul h.orth]
    have hz : (fun k => l k * zeroMode (l k)) = (fun _ : ι => (0 : ℝ)) := by
      funext k
      by_cases hk : l k = 0 <;> simp [zeroMode, hk]
    rw [hz]
    simp [form]

theorem dual_complement (h : OrthoDiag A U l) : dual U l * A + pole U l = 1 := by
  rw [show A = form U l from h.eq, dual, form_mul h.orth, pole]
  have h1 : (fun k => (l k)⁻¹ * l k + zeroMode (l k)) = fun _ => (1 : ℝ) := by
    funext k
    by_cases hk : l k = 0 <;> simp [zeroMode, hk]
  unfold form
  rw [← Matrix.add_mul, ← Matrix.mul_add, diagonal_add, h1,
    diagonal_one, Matrix.mul_one]
  exact Matrix.mul_eq_one_comm.mp h.orth

theorem pole_fixed_iff (h : OrthoDiag A U l) (x : ι → ℝ) :
    pole U l *ᵥ x = x ↔ A *ᵥ x = 0 := by
  constructor
  · intro hx
    rw [← hx, Matrix.mulVec_mulVec, (pole_orthogonal h).2.2, Matrix.zero_mulVec]
  · intro hx
    have e := congrArg (fun B => B *ᵥ x) (dual_complement h)
    simpa only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero,
      zero_add, Matrix.one_mulVec] using e

theorem pole_zero_iff (h : OrthoDiag A U l) : pole U l = 0 ↔ A.det ≠ 0 := by
  constructor
  · intro hp hd
    obtain ⟨x,hx,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
    have e := (pole_fixed_iff h x).mpr he
    rw [hp, Matrix.zero_mulVec] at e
    exact hx e.symm
  · intro hd
    have hz : (fun k => zeroMode (l k)) = (fun _ : ι => (0 : ℝ)) := by
      funext k
      simp [zeroMode, h.l_ne_zero hd k]
    simp [pole, hz, form]

end RecognitionPhysics.Gravity.SevenGaps.GaussianModes

end
