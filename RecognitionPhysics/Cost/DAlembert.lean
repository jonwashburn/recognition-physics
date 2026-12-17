import Mathlib

/-!
# The d'Alembert functional equation: algebra and ODE uniqueness

A function `H : ℝ → ℝ` satisfies the d'Alembert equation when
`H (t + u) + H (t - u) = 2 * H t * H u` for all `t`, `u`.

This file collects the elementary consequences used later:

* `dAlembert_even`, `dAlembert_double`, `dAlembert_product`,
  `dAlembert_diff_square`: algebraic identities that hold for every solution
  with `H 0 = 1`;
* `even_deriv_at_zero`: an even function has zero derivative at the origin;
* `ode_zero_uniqueness`, `ode_cosh_uniqueness_contdiff`: the only `C²` solution
  of `f'' = f` with `f 0 = 1`, `f' 0 = 0` is `cosh`.
-/

namespace RecognitionPhysics
namespace Cost
namespace FunctionalEquation

open Real

/-! ## Algebraic identities -/

/-- An even function that is differentiable at the origin has derivative zero
there. -/
theorem even_deriv_at_zero (H : ℝ → ℝ)
  (h_even : Function.Even H) (h_diff : DifferentiableAt ℝ H 0) : deriv H 0 = 0 := by
  -- For even functions, the derivative at 0 is 0
  let negFun : ℝ → ℝ := fun x => -x
  have h1 : deriv H 0 = deriv (H ∘ negFun) 0 := by
    congr 1
    ext x
    simp only [Function.comp_apply, negFun]
    exact (h_even x).symm
  have h2 : deriv (H ∘ negFun) 0 = -deriv H 0 := by
    have hd : DifferentiableAt ℝ negFun 0 := differentiable_neg.differentiableAt
    have h_diff_neg : DifferentiableAt ℝ H (negFun 0) := by simp [negFun]; exact h_diff
    have hchain := deriv_comp (x := (0 : ℝ)) h_diff_neg hd
    rw [hchain]
    simp only [negFun, neg_zero]
    have hdn : deriv negFun 0 = -1 := congrFun deriv_neg' 0
    rw [hdn]
    ring
  rw [h1] at h2
  linarith

/-- Every d'Alembert solution with `H 0 = 1` is even. -/
lemma dAlembert_even
  (H : ℝ → ℝ)
  (h_one : H 0 = 1)
  (h_dAlembert : ∀ t u, H (t+u) + H (t-u) = 2 * H t * H u) :
  Function.Even H := by
  intro u
  have h := h_dAlembert 0 u
  simpa [h_one, zero_add, sub_eq_add_neg, two_mul] using h

/-- Doubling formula: `H (2 t) = 2 (H t)² - 1`. -/
lemma dAlembert_double
  (H : ℝ → ℝ)
  (h_one : H 0 = 1)
  (h_dAlembert : ∀ t u, H (t+u) + H (t-u) = 2 * H t * H u) (t : ℝ) :
  H (2 * t) = 2 * (H t)^2 - 1 := by
  have h := h_dAlembert t t
  have h' : H (t + t) = 2 * (H t)^2 - 1 := by
    -- H(2t) + H(0) = 2 H(t)^2
    have h0 : H (t + t) + 1 = 2 * H t * H t := by
      simpa [h_one] using h
    have h1 : H (t + t) = 2 * H t * H t - 1 := by
      linarith
    simpa [pow_two, mul_assoc] using h1
  simpa [two_mul] using h'

/-- Product formula: `H (t + u) * H (t - u) = (H t)² + (H u)² - 1`. -/
lemma dAlembert_product
  (H : ℝ → ℝ)
  (h_one : H 0 = 1)
  (h_dAlembert : ∀ t u, H (t+u) + H (t-u) = 2 * H t * H u) :
  ∀ t u, H (t+u) * H (t-u) = (H t)^2 + (H u)^2 - 1 := by
  intro t u
  have h := h_dAlembert (t + u) (t - u)
  have h' : H (2 * t) + H (2 * u) = 2 * H (t + u) * H (t - u) := by
    -- (t+u)+(t-u)=2t and (t+u)-(t-u)=2u
    simpa [two_mul, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using h
  have h2t : H (2 * t) = 2 * (H t)^2 - 1 := dAlembert_double H h_one h_dAlembert t
  have h2u : H (2 * u) = 2 * (H u)^2 - 1 := dAlembert_double H h_one h_dAlembert u
  have h'' : 2 * H (t + u) * H (t - u) = (2 * (H t)^2 - 1) + (2 * (H u)^2 - 1) := by
    calc
      2 * H (t + u) * H (t - u) = H (2 * t) + H (2 * u) := by linarith [h']
      _ = (2 * (H t)^2 - 1) + (2 * (H u)^2 - 1) := by simp [h2t, h2u]
  linarith

/-- Difference formula:
`(H (t + u) - H (t - u))² = 4 ((H t)² - 1) ((H u)² - 1)`. -/
lemma dAlembert_diff_square
  (H : ℝ → ℝ)
  (h_one : H 0 = 1)
  (h_dAlembert : ∀ t u, H (t+u) + H (t-u) = 2 * H t * H u) :
  ∀ t u,
    (H (t+u) - H (t-u))^2 = 4 * ((H t)^2 - 1) * ((H u)^2 - 1) := by
  intro t u
  have h_sum : H (t+u) + H (t-u) = 2 * H t * H u := h_dAlembert t u
  have h_prod : H (t+u) * H (t-u) = (H t)^2 + (H u)^2 - 1 :=
    dAlembert_product H h_one h_dAlembert t u
  calc
    (H (t+u) - H (t-u))^2
        = (H (t+u) + H (t-u))^2 - 4 * (H (t+u) * H (t-u)) := by ring
    _ = (2 * H t * H u)^2 - 4 * ((H t)^2 + (H u)^2 - 1) := by
      simp [h_sum, h_prod]
    _ = 4 * ((H t)^2 - 1) * ((H u)^2 - 1) := by ring

/-! ## Uniqueness for the linear ODE `f'' = f` -/

/-- Helper: derivative of exp(-s) is -exp(-s). -/
lemma deriv_exp_neg (t : ℝ) : deriv (fun s => Real.exp (-s)) t = -Real.exp (-t) := by
  have h := Real.hasDerivAt_exp (-t)
  have hc : HasDerivAt (fun s => -s) (-1) t := by
    have := hasDerivAt_neg (x := t)
    simp at this ⊢
    exact this
  have hcomp := h.comp t hc
  simp at hcomp
  exact hcomp.deriv

/-- Diagonalization of the ODE f'' = f into f' ± f components. -/
lemma ode_diagonalization (f : ℝ → ℝ)
    (h_diff2 : ContDiff ℝ 2 f)
    (h_ode : ∀ t, deriv (deriv f) t = f t) :
    (∀ t, deriv (fun s => deriv f s - f s) t = -(deriv f t - f t)) ∧
    (∀ t, deriv (fun s => deriv f s + f s) t = deriv f t + f t) := by
  have h_diff1 : Differentiable ℝ f := h_diff2.differentiable (by decide : (2 : WithTop ℕ∞) ≠ 0)
  have h_deriv_contdiff : ContDiff ℝ 1 (deriv f) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl] at h_diff2
    rw [contDiff_succ_iff_deriv] at h_diff2
    exact h_diff2.2.2
  have h_diff_deriv : Differentiable ℝ (deriv f) := h_deriv_contdiff.differentiable (by decide : (1 : WithTop ℕ∞) ≠ 0)
  constructor
  · intro t
    have h1 : deriv (fun s => deriv f s - f s) t = deriv (deriv f) t - deriv f t := by
      apply deriv_sub h_diff_deriv.differentiableAt h_diff1.differentiableAt
    rw [h1, h_ode t]
    ring
  · intro t
    have h2 : deriv (fun s => deriv f s + f s) t = deriv (deriv f) t + deriv f t := by
      apply deriv_add h_diff_deriv.differentiableAt h_diff1.differentiableAt
    rw [h2, h_ode t]
    ring

/-- If g' = -g and g(0) = 0, then g = 0. -/
lemma deriv_neg_self_zero (g : ℝ → ℝ)
    (h_diff : Differentiable ℝ g)
    (h_deriv : ∀ t, deriv g t = -g t)
    (h_g0 : g 0 = 0) :
    ∀ t, g t = 0 := by
  have h_const : ∀ t, deriv (fun s => g s * Real.exp s) t = 0 := by
    intro t
    have h1 : deriv (fun s => g s * Real.exp s) t =
              deriv g t * Real.exp t + g t * deriv Real.exp t := by
      apply deriv_mul h_diff.differentiableAt Real.differentiable_exp.differentiableAt
    rw [h1, Real.deriv_exp, h_deriv t]
    ring
  have h_diff_prod : Differentiable ℝ (fun s => g s * Real.exp s) := by
    apply Differentiable.mul h_diff Real.differentiable_exp
  have h_is_const := is_const_of_deriv_eq_zero h_diff_prod h_const
  intro t
  specialize h_is_const t 0
  simp only [Real.exp_zero, mul_one] at h_is_const
  have h_exp_pos : Real.exp t > 0 := Real.exp_pos t
  have h_exp_ne : Real.exp t ≠ 0 := h_exp_pos.ne'
  have h_eq : g t * Real.exp t = g 0 := h_is_const
  calc g t = g t * Real.exp t / Real.exp t := by field_simp
    _ = g 0 / Real.exp t := by rw [h_eq]
    _ = 0 / Real.exp t := by rw [h_g0]
    _ = 0 := by simp

/-- If h' = h and h(0) = 0, then h = 0. -/
lemma deriv_pos_self_zero (h : ℝ → ℝ)
    (h_diff : Differentiable ℝ h)
    (h_deriv : ∀ t, deriv h t = h t)
    (h_h0 : h 0 = 0) :
    ∀ t, h t = 0 := by
  have h_const : ∀ t, deriv (fun s => h s * Real.exp (-s)) t = 0 := by
    intro t
    have h1 : deriv (fun s => h s * Real.exp (-s)) t =
              deriv h t * Real.exp (-t) + h t * deriv (fun s => Real.exp (-s)) t := by
      apply deriv_mul h_diff.differentiableAt
      exact (Real.differentiable_exp.comp differentiable_neg).differentiableAt
    rw [h1, deriv_exp_neg, h_deriv t]
    ring
  have h_diff_prod : Differentiable ℝ (fun s => h s * Real.exp (-s)) := by
    apply Differentiable.mul h_diff
    exact Real.differentiable_exp.comp differentiable_neg
  have h_is_const := is_const_of_deriv_eq_zero h_diff_prod h_const
  intro t
  specialize h_is_const t 0
  simp only [neg_zero, Real.exp_zero, mul_one] at h_is_const
  have h_exp_pos : Real.exp (-t) > 0 := Real.exp_pos (-t)
  have h_exp_ne : Real.exp (-t) ≠ 0 := h_exp_pos.ne'
  have h_eq : h t * Real.exp (-t) = h 0 := h_is_const
  calc h t = h t * Real.exp (-t) / Real.exp (-t) := by field_simp
    _ = h 0 / Real.exp (-t) := by rw [h_eq]
    _ = 0 / Real.exp (-t) := by rw [h_h0]
    _ = 0 := by simp

/-- The only `C²` solution of `f'' = f` with `f 0 = 0` and `f' 0 = 0` is the
zero function. -/
theorem ode_zero_uniqueness (f : ℝ → ℝ)
    (h_diff2 : ContDiff ℝ 2 f)
    (h_ode : ∀ t, deriv (deriv f) t = f t)
    (h_f0 : f 0 = 0)
    (h_f'0 : deriv f 0 = 0) :
    ∀ t, f t = 0 := by
  have ⟨h_minus, h_plus⟩ := ode_diagonalization f h_diff2 h_ode
  have h_diff1 : Differentiable ℝ f := h_diff2.differentiable (by decide : (2 : WithTop ℕ∞) ≠ 0)
  have h_deriv_contdiff : ContDiff ℝ 1 (deriv f) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl] at h_diff2
    rw [contDiff_succ_iff_deriv] at h_diff2
    exact h_diff2.2.2
  have h_diff_deriv : Differentiable ℝ (deriv f) := h_deriv_contdiff.differentiable (by decide : (1 : WithTop ℕ∞) ≠ 0)
  let g := fun s => deriv f s - f s
  let hf := fun s => deriv f s + f s
  have hg_diff : Differentiable ℝ g := h_diff_deriv.sub h_diff1
  have hh_diff : Differentiable ℝ hf := h_diff_deriv.add h_diff1
  have hg0 : g 0 = 0 := by simp [g, h_f0, h_f'0]
  have hh0 : hf 0 = 0 := by simp [hf, h_f0, h_f'0]
  have hg_deriv : ∀ t, deriv g t = -g t := h_minus
  have hh_deriv : ∀ t, deriv hf t = hf t := h_plus
  have hg_zero := deriv_neg_self_zero g hg_diff hg_deriv hg0
  have hh_zero := deriv_pos_self_zero hf hh_diff hh_deriv hh0
  intro t
  have hgt := hg_zero t
  have hht := hh_zero t
  simp only [g, hf] at hgt hht
  linarith

/-- `cosh'' = cosh`. -/
theorem cosh_second_deriv_eq : ∀ t, deriv (deriv (fun x => Real.cosh x)) t = Real.cosh t := by
  intro t
  have h1 : deriv (fun x => Real.cosh x) = Real.sinh := Real.deriv_cosh
  rw [h1]
  have h2 : deriv Real.sinh = Real.cosh := Real.deriv_sinh
  exact congrFun h2 t

/-- The only `C²` solution of `H'' = H` with `H 0 = 1` and `H' 0 = 0` is
`cosh`. -/
theorem ode_cosh_uniqueness_contdiff (H : ℝ → ℝ)
    (h_diff : ContDiff ℝ 2 H)
    (h_ode : ∀ t, deriv (deriv H) t = H t)
    (h_H0 : H 0 = 1)
    (h_H'0 : deriv H 0 = 0) :
    ∀ t, H t = Real.cosh t := by
  let g := fun t => H t - Real.cosh t
  have hg_diff : ContDiff ℝ 2 g := h_diff.sub Real.contDiff_cosh
  have hg_ode : ∀ t, deriv (deriv g) t = g t := by
    intro t
    have h1 : deriv g = fun s => deriv H s - deriv Real.cosh s := by
      ext s; apply deriv_sub
      · exact (h_diff.differentiable (by decide : (2 : WithTop ℕ∞) ≠ 0)).differentiableAt
      · exact Real.differentiable_cosh.differentiableAt
    have h2 : deriv (deriv g) t = deriv (deriv H) t - deriv (deriv Real.cosh) t := by
      have hH_diff1 : ContDiff ℝ 1 (deriv H) := by
        rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl] at h_diff
        rw [contDiff_succ_iff_deriv] at h_diff
        exact h_diff.2.2
      have hcosh_diff1 : ContDiff ℝ 1 (deriv Real.cosh) := by
        rw [Real.deriv_cosh]; exact Real.contDiff_sinh
      rw [h1]; apply deriv_sub
      · exact hH_diff1.differentiable (by decide : (1 : WithTop ℕ∞) ≠ 0) |>.differentiableAt
      · exact hcosh_diff1.differentiable (by decide : (1 : WithTop ℕ∞) ≠ 0) |>.differentiableAt
    rw [h2, h_ode t, cosh_second_deriv_eq t]
  have hg0 : g 0 = 0 := by simp [g, h_H0, Real.cosh_zero]
  have hg'0 : deriv g 0 = 0 := by
    have h1 : deriv g 0 = deriv H 0 - deriv Real.cosh 0 := by
      apply deriv_sub
      · exact (h_diff.differentiable (by decide : (2 : WithTop ℕ∞) ≠ 0)).differentiableAt
      · exact Real.differentiable_cosh.differentiableAt
    rw [h1, h_H'0, Real.deriv_cosh, Real.sinh_zero]; ring
  have hg_zero := ode_zero_uniqueness g hg_diff hg_ode hg0 hg'0
  intro t
  have := hg_zero t
  simp only [g] at this; linarith

end FunctionalEquation
end Cost
end RecognitionPhysics
