import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonHistoryEnergy

open scoped BigOperators InnerProductSpace

noncomputable section

theorem monodromy_separation {n : ℕ} {m v : Fin n → ℂ}
    (hm : Function.Injective m)
    (h : ∀ k : Fin n, ∑ j, v j * m j ^ (k : ℕ) = 0) : v = 0 :=
  Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hm h

theorem exp_time_injective {n : ℕ} {t : Fin n → ℝ}
    (ht : Function.Injective t) {c : ℝ} (hc : c ≠ 0) :
    Function.Injective (fun j => Real.exp (c * t j)) := by
  intro i j hij
  apply ht
  exact mul_left_cancel₀ hc (Real.exp_injective hij)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem coherent_phase_energy_bound (b u : E) (θ : ℝ)
    (hphase : 2 * (inner ℂ b u).im = θ) :
    θ ^ 2 ≤ 4 * ‖b‖ ^ 2 * ‖u‖ ^ 2 := by
  have h := (Complex.abs_im_le_norm (inner ℂ b u)).trans
    (norm_inner_le_norm b u)
  have habs := abs_le.mp h
  have hn : 0 ≤ ‖b‖ * ‖u‖ := mul_nonneg (norm_nonneg b) (norm_nonneg u)
  nlinarith [sq_nonneg ((inner ℂ b u).im),
    mul_nonneg (sub_nonneg.mpr habs.2) (sub_nonneg.mpr habs.1)]

theorem coherent_phase_energy_lower (b u : E) (θ : ℝ) (hu : u ≠ 0)
    (hphase : 2 * (inner ℂ b u).im = θ) :
    θ ^ 2 / (4 * ‖u‖ ^ 2) ≤ ‖b‖ ^ 2 := by
  have hp : 0 < 4 * ‖u‖ ^ 2 := by positivity
  apply (div_le_iff₀ hp).mpr
  nlinarith [coherent_phase_energy_bound b u θ hphase]

theorem delay_probe_cost_upper {q t e h : ℝ}
    (hq : 0 < q) (ht : t ≠ 0) (he : 0 < e) (hh : 0 < h)
    (hlower : 4 * t ^ 2 * e / (Real.pi ^ 2 * h ^ 2) ≤ q) :
    Real.pi ^ 2 / (4 * q) ≤ Real.pi ^ 4 * h ^ 2 / (16 * t ^ 2 * e) := by
  have hp : 0 < Real.pi := Real.pi_pos
  have ht2 : 0 < t ^ 2 := sq_pos_of_ne_zero ht
  apply (div_le_div_iff₀ (by positivity : 0 < 4 * q)
    (by positivity : 0 < 16 * t ^ 2 * e)).mpr
  have hx := (div_le_iff₀ (by positivity : 0 < Real.pi ^ 2 * h ^ 2)).mp hlower
  nlinarith [mul_nonneg (sq_nonneg Real.pi) (sub_nonneg.mpr hx)]

end
end RecognitionPhysics.Derivation.Foundation.NativePhotonHistoryEnergy
