import Mathlib
import RecognitionPhysics.Derivation.Cost.AczelTheorem

namespace RecognitionPhysics.Derivation.Cost.CauchyAuxiliary

open Real FunctionalEquation

noncomputable section

def cauchyAux (H : ℝ → ℝ) (t : ℝ) : ℝ :=
  H t + Real.sqrt (H t ^ 2 - 1)

theorem cauchyAux_at_zero (H : ℝ → ℝ) (h_one : H 0 = 1) : cauchyAux H 0 = 1 := by
  simp [cauchyAux, h_one]

theorem cauchyAux_pos (H : ℝ → ℝ) (t : ℝ) (ht : 1 ≤ H t) : 0 < cauchyAux H t := by
  unfold cauchyAux
  have h_sq : 0 ≤ H t ^ 2 - 1 := by nlinarith
  have h_sqrt : 0 ≤ Real.sqrt (H t ^ 2 - 1) := Real.sqrt_nonneg _
  linarith

theorem H_from_phi (H : ℝ → ℝ) (t : ℝ) (ht : 1 ≤ H t) :
    H t = (cauchyAux H t + (cauchyAux H t)⁻¹) / 2 := by
  unfold cauchyAux
  set s := Real.sqrt (H t ^ 2 - 1)
  have hs_sq : s ^ 2 = H t ^ 2 - 1 := by
    exact Real.sq_sqrt (by nlinarith : 0 ≤ H t ^ 2 - 1)
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have h_pos : 0 < H t + s := by linarith
  have h_inv : (H t + s)⁻¹ = H t - s := by
    have : (H t + s) * (H t - s) = 1 := by nlinarith [hs_sq]
    rw [eq_comm, inv_eq_of_mul_eq_one_right this]
  rw [h_inv]
  ring

def H_PhiMultiplicative (H : ℝ → ℝ) : Prop :=
  ∀ t u, 1 ≤ H t → 1 ≤ H u → cauchyAux H (t + u) = cauchyAux H t * cauchyAux H u

def H_CauchyToExponential : Prop :=
  ∀ (f : ℝ → ℝ),
    Continuous f →
    (∀ t, 0 < f t) →
    f 0 = 1 →
    (∀ t u, f (t + u) = f t * f u) →
    ∃ lam : ℝ, ∀ t, f t = Real.exp (lam * t)

theorem aczel_classification_conditional
    (H : ℝ → ℝ)
    (h_one : H 0 = 1)
    (h_cont : Continuous H)
    (h_dA : ∀ t u, H (t + u) + H (t - u) = 2 * H t * H u)
    (h_phi_mult : H_PhiMultiplicative H)
    (h_cauchy : H_CauchyToExponential)
    (h_ge_one : ∀ t, 1 ≤ H t) :
    ∃ lam : ℝ, ∀ t, H t = Real.cosh (lam * t) := by
  have h_phi_cont : Continuous (cauchyAux H) := by
    unfold cauchyAux
    exact h_cont.add ((h_cont.pow 2).sub continuous_const).sqrt
  have h_phi_pos : ∀ t, 0 < cauchyAux H t := fun t => cauchyAux_pos H t (h_ge_one t)
  have h_phi_zero : cauchyAux H 0 = 1 := cauchyAux_at_zero H h_one
  have h_phi_cauchy : ∀ t u, cauchyAux H (t + u) = cauchyAux H t * cauchyAux H u :=
    fun t u => h_phi_mult t u (h_ge_one t) (h_ge_one u)
  obtain ⟨lam_, hlam⟩ := h_cauchy (cauchyAux H) h_phi_cont h_phi_pos h_phi_zero h_phi_cauchy
  refine ⟨lam_, fun t => ?_⟩
  have h_phi_exp : cauchyAux H t = Real.exp (lam_ * t) := hlam t
  have h_phi_neg : cauchyAux H (-t) = Real.exp (-(lam_ * t)) := by
    rw [hlam (-t)]; ring_nf
  have h_H_from_phi := H_from_phi H t (h_ge_one t)
  rw [h_phi_exp] at h_H_from_phi
  rw [Real.cosh_eq]
  convert h_H_from_phi using 1
  rw [exp_neg]

end

end RecognitionPhysics.Derivation.Cost.CauchyAuxiliary
