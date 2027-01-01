import Mathlib

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Foundation.TurningKept

open Matrix Complex

noncomputable section

def turnZ (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![(Real.cos θ : ℂ), -(Real.sin θ : ℂ), 0; (Real.sin θ : ℂ), (Real.cos θ : ℂ), 0; 0, 0, 1]

def quarterLight : Matrix (Fin 3) (Fin 3) ℂ := !![0, -1, 0; 1, 0, 0; 0, 0, 1]

def circPlus : Fin 3 → ℂ := ![1, -Complex.I, 0]

def circMinus : Fin 3 → ℂ := ![1, Complex.I, 0]

theorem exp_I_real (θ : ℝ) : Complex.exp (θ * Complex.I) = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

theorem turn_circular_plus (θ : ℝ) : turnZ θ *ᵥ circPlus = Complex.exp (θ * Complex.I) • circPlus := by
  rw [exp_I_real]
  ext a
  fin_cases a <;> simp [turnZ, circPlus, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  all_goals (ring_nf; simp [Complex.I_sq])

theorem turn_circular_minus (θ : ℝ) : turnZ θ *ᵥ circMinus = Complex.exp (-(θ * Complex.I)) • circMinus := by
  rw [show -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring, exp_I_real, Real.cos_neg,
    Real.sin_neg]
  ext a
  fin_cases a <;> simp [turnZ, circMinus, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  all_goals (ring_nf; simp [Complex.I_sq])

theorem across_is_two_circular (v : Fin 3 → ℂ) (hv : v 2 = 0) :
    v = ((v 0 + Complex.I * v 1) / 2) • circPlus + ((v 0 - Complex.I * v 1) / 2) • circMinus := by
  ext a
  fin_cases a
  · simp [circPlus, circMinus]; ring
  · simp [circPlus, circMinus]; ring_nf; simp [Complex.I_sq]
  · simp [circPlus, circMinus, hv]

theorem light_quarter_sectors (v : Fin 3 → ℂ) (hv : v 2 = 0) (hv0 : v ≠ 0) (lam : ℂ) (h : quarterLight *ᵥ v = lam • v) :
    lam = Complex.I ∨ lam = -Complex.I := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [quarterLight, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0 h1

  have hsq : (lam ^ 2 + 1) * v 0 = 0 ∧ (lam ^ 2 + 1) * v 1 = 0 := by
    constructor
    · linear_combination (-lam) * h0 + h1
    · linear_combination (-1 : ℂ) * h0 + (-lam) * h1
  have hl : lam ^ 2 + 1 = 0 := by
    by_contra hne
    apply hv0
    ext a
    fin_cases a
    · exact (mul_eq_zero.mp hsq.1).resolve_left hne
    · exact (mul_eq_zero.mp hsq.2).resolve_left hne
    · exact hv
  have hfac : (lam - Complex.I) * (lam + Complex.I) = 0 := by
    linear_combination hl - Complex.I_sq
  rcases mul_eq_zero.mp hfac with h | h
  · left; linear_combination h
  · right; linear_combination h

theorem along_is_zero (θ : ℝ) : turnZ θ *ᵥ ![0, 0, 1] = ![0, 0, 1] := by
  ext a
  fin_cases a <;> simp [turnZ, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

end

end RecognitionPhysics.Derivation.Foundation.TurningKept
