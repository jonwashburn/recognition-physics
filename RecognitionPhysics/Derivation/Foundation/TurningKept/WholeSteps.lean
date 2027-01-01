import Mathlib

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RecognitionPhysics.Derivation.Foundation.TurningKept

open Matrix Complex

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def stepC (B : Matrix ι ι ℂ) (p c : ι → ℂ) : ι → ℂ := (2 : ℂ) • (B *ᵥ c) - p

theorem sector_step (B R : Matrix ι ι ℂ) (hRB : R * B = B * R) (lam : ℂ) (p c : ι → ℂ)
    (hp : R *ᵥ p = lam • p) (hc : R *ᵥ c = lam • c) : R *ᵥ stepC B p c = lam • stepC B p c := by
  unfold stepC
  rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hRB, ← Matrix.mulVec_mulVec, hc, hp,
    Matrix.mulVec_smul, smul_sub, smul_comm lam (2 : ℂ)]

def runC (B : Matrix ι ι ℂ) (p c : ι → ℂ) : ℕ → (ι → ℂ) × (ι → ℂ)
  | 0 => (p, c)
  | t + 1 => ((runC B p c t).2, stepC B (runC B p c t).1 (runC B p c t).2)

theorem sector_run (B R : Matrix ι ι ℂ) (hRB : R * B = B * R) (lam : ℂ) (p c : ι → ℂ)
    (hp : R *ᵥ p = lam • p) (hc : R *ᵥ c = lam • c) (t : ℕ) :
    R *ᵥ (runC B p c t).1 = lam • (runC B p c t).1 ∧ R *ᵥ (runC B p c t).2 = lam • (runC B p c t).2 := by
  induction t with
  | zero => exact ⟨hp, hc⟩
  | succ t ih =>
    refine ⟨ih.2, ?_⟩
    exact sector_step B R hRB lam _ _ ih.1 ih.2

theorem pow_mulVec_eigen (R : Matrix ι ι ℂ) (lam : ℂ) (v : ι → ℂ) (hv : R *ᵥ v = lam • v) (N : ℕ) :
    (R ^ N) *ᵥ v = lam ^ N • v := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul, ih, smul_smul, pow_succ, mul_comm]

theorem sector_root_of_unity (R : Matrix ι ι ℂ) (N : ℕ) (hN : 0 < N) (hR : R ^ N = 1) (lam : ℂ) (v : ι → ℂ)
    (hv0 : v ≠ 0) (hv : R *ᵥ v = lam • v) :
    ∃ m : ℕ, m < N ∧ lam = Complex.exp (2 * Real.pi * Complex.I * m / N) := by
  have hpow : lam ^ N = 1 := by
    have h := pow_mulVec_eigen R lam v hv N
    rw [hR, Matrix.one_mulVec] at h
    have h2 : (lam ^ N - 1) • v = 0 := by rw [sub_smul, ← h, one_smul, sub_self]
    rcases smul_eq_zero.mp h2 with h3 | h3
    · exact sub_eq_zero.mp h3
    · exact absurd h3 hv0
  haveI : NeZero N := ⟨Nat.pos_iff_ne_zero.mp hN⟩
  have hprim := Complex.isPrimitiveRoot_exp N (Nat.pos_iff_ne_zero.mp hN)
  obtain ⟨m, hm, hmeq⟩ := hprim.eq_pow_of_pow_eq_one hpow
  refine ⟨m, hm, ?_⟩
  rw [← hmeq, ← Complex.exp_nat_mul]
  congr 1
  ring

theorem whole_steps (ℓ : ℝ) (U : ℝ → ℂ) (hU : ∀ θ : ℝ, U θ = Complex.exp (Complex.I * θ * ℓ))
    (hfull : U (2 * Real.pi) = 1) : ∃ n : ℤ, ℓ = n := by
  rw [hU, Complex.exp_eq_one_iff] at hfull
  obtain ⟨n, hn⟩ := hfull
  refine ⟨n, ?_⟩
  have hpi : (2 * Real.pi : ℂ) * Complex.I ≠ 0 := by
    apply mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have h2 : ((ℓ : ℂ) - n) * (2 * Real.pi * Complex.I) = 0 := by
    push_cast at hn ⊢
    linear_combination hn
  rcases mul_eq_zero.mp h2 with h | h
  · exact_mod_cast sub_eq_zero.mp h
  · exact absurd h hpi

theorem half_steps_counted_twice (ℓ : ℝ) (U : ℝ → ℂ) (hU : ∀ θ : ℝ, U θ = Complex.exp (Complex.I * θ * ℓ))
    (hfull : U (2 * Real.pi) = -1) : ∃ n : ℤ, ℓ - 1 / 2 = n := by
  apply whole_steps (ℓ - 1 / 2) (fun θ => Complex.exp (Complex.I * θ * ((ℓ - 1 / 2 : ℝ) : ℂ))) (fun θ => rfl)
  have e : Complex.I * ((2 * Real.pi : ℝ) : ℂ) * ((ℓ - 1 / 2 : ℝ) : ℂ) =
      Complex.I * ((2 * Real.pi : ℝ) : ℂ) * (ℓ : ℂ) + (-(Real.pi : ℂ) * Complex.I) := by
    push_cast; ring
  show Complex.exp (Complex.I * ((2 * Real.pi : ℝ) : ℂ) * ((ℓ - 1 / 2 : ℝ) : ℂ)) = 1
  rw [e, Complex.exp_add, ← hU, hfull]
  rw [show -(Real.pi : ℂ) * Complex.I = -((Real.pi : ℂ) * Complex.I) by ring, Complex.exp_neg, Complex.exp_pi_mul_I]
  norm_num

theorem cube_reads_mod_four (ℓ : ℤ) :
    Complex.exp (2 * Real.pi * Complex.I * ℓ / 4) = Complex.exp (2 * Real.pi * Complex.I * (ℓ % 4 : ℤ) / 4) := by
  have hdiv : ℓ = 4 * (ℓ / 4) + ℓ % 4 := by omega
  conv_lhs => rw [hdiv]
  push_cast
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (4 * ((ℓ / 4 : ℤ) : ℂ) + ((ℓ % 4 : ℤ) : ℂ)) / 4 =
      2 * Real.pi * Complex.I * ((ℓ % 4 : ℤ) : ℂ) / 4 + ((ℓ / 4 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by ring]
  rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem pairing_reads_sine (R : Matrix ι ι ℂ) (hU : Rᴴ * R = 1) (θ : ℂ) (v : ι → ℂ)
    (hv : R *ᵥ v = Complex.exp (θ * Complex.I) • v) :
    (R - Rᴴ) *ᵥ v = (2 * Complex.I * Complex.sin θ) • v := by
  have hH : Rᴴ *ᵥ v = Complex.exp (-(θ * Complex.I)) • v := by
    have h := congrArg (fun w => Rᴴ *ᵥ w) hv
    simp only [Matrix.mulVec_mulVec, hU, Matrix.one_mulVec, Matrix.mulVec_smul] at h
    have h2 := congrArg (fun w => Complex.exp (-(θ * Complex.I)) • w) h
    simp only [smul_smul, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_smul] at h2
    exact h2.symm
  rw [Matrix.sub_mulVec, hv, hH, ← sub_smul]
  congr 1
  rw [show -(θ * Complex.I) = (-θ) * Complex.I by ring, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg,
    Complex.sin_neg]
  ring

theorem quarter_reads :
    Complex.sin (Real.pi * 0 / 2) = 0 ∧ Complex.sin (Real.pi * 1 / 2) = 1 ∧ Complex.sin (Real.pi * 2 / 2) = 0 ∧
      Complex.sin (Real.pi * 3 / 2) = -1 := by
  refine ⟨by simp, by rw [mul_one]; exact Complex.sin_pi_div_two, by rw [mul_div_assoc]; norm_num, ?_⟩
  rw [show (Real.pi : ℂ) * 3 / 2 = Real.pi / 2 + Real.pi by ring, Complex.sin_add_pi, Complex.sin_pi_div_two]

end

end RecognitionPhysics.Derivation.Foundation.TurningKept
