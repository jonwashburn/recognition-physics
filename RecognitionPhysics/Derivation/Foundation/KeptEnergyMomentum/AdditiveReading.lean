import Mathlib

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum

open Real

theorem whole_rate_is_sum (x y : ℝ) (hx : 0 < x) (hy : 0 < y) : -Real.log (x * y) = -Real.log x + -Real.log y := by
  rw [Real.log_mul hx.ne' hy.ne']
  ring

theorem additive_continuous_is_linear (F : ℝ → ℝ) (hF : Continuous F) (hadd : ∀ a b, F (a + b) = F a + F b) (x : ℝ) :
    F x = F 1 * x := by
  let f : ℝ →+ ℝ := AddMonoidHom.mk' F hadd
  have hf : Continuous f := hF
  have h := map_real_smul f hf x 1
  simp only [smul_eq_mul, mul_one] at h
  rw [mul_comm]
  exact h

theorem additive_reading_is_rate (G : ℝ → ℝ) (hmul : ∀ x y, 0 < x → 0 < y → G (x * y) = G x + G y)
    (hcont : Continuous fun E : ℝ => G (Real.exp (-E))) (x : ℝ) (hx : 0 < x) :
    G x = G (Real.exp (-1)) * (-Real.log x) := by
  set F : ℝ → ℝ := fun E => G (Real.exp (-E)) with hFdef
  have hadd : ∀ a b, F (a + b) = F a + F b := by
    intro a b
    simp only [hFdef]
    rw [neg_add, Real.exp_add]
    exact hmul _ _ (Real.exp_pos _) (Real.exp_pos _)
  have hlin := additive_continuous_is_linear F hcont hadd (-Real.log x)
  simp only [hFdef] at hlin
  rw [neg_neg, Real.exp_log hx] at hlin
  exact hlin

noncomputable def combinationValue (E : ℝ) : ℝ := Real.sinh (2 * E)

theorem combination_value_not_additive :
    ¬ ∀ a b : ℝ, combinationValue (a + b) = combinationValue a + combinationValue b := by
  intro h
  have h1 := h (1 / 2) (1 / 2)
  unfold combinationValue at h1
  have e1 : (2 : ℝ) * (1 / 2 + 1 / 2) = 2 * 1 := by norm_num
  have e2 : (2 : ℝ) * (1 / 2) = 1 := by norm_num
  rw [e1, e2, Real.sinh_two_mul] at h1
  have hs : 0 < Real.sinh 1 := Real.sinh_pos_iff.mpr one_pos
  have hc : 1 < Real.cosh 1 := Real.one_lt_cosh.mpr one_ne_zero
  nlinarith

def EnergyIsTheAdditiveReading (energy : ℝ → ℝ) : Prop :=
  (∀ x y, 0 < x → 0 < y → energy (x * y) = energy x + energy y) ∧ Continuous fun E : ℝ => energy (Real.exp (-E))

theorem energy_is_rate_of_additive (energy : ℝ → ℝ) (h : EnergyIsTheAdditiveReading energy) (x : ℝ) (hx : 0 < x) :
    energy x = energy (Real.exp (-1)) * (-Real.log x) :=
  additive_reading_is_rate energy h.1 h.2 x hx

theorem rate_is_additive_reading : EnergyIsTheAdditiveReading fun x => -Real.log x := by
  refine ⟨fun x y hx hy => whole_rate_is_sum x y hx hy, ?_⟩
  have : (fun E : ℝ => -Real.log (Real.exp (-E))) = fun E => E := by
    funext E; rw [Real.log_exp]; ring
  rw [this]
  exact continuous_id

theorem phase_additive_reading_is_zero (F : ℝ → ℝ) (hF : Continuous F) (hadd : ∀ a b, F (a + b) = F a + F b)
    (hper : ∀ θ, F (θ + 2 * Real.pi) = F θ) (θ : ℝ) : F θ = 0 := by
  have hlin := additive_continuous_is_linear F hF hadd
  have h0 : F 0 = 0 := by
    have := hadd 0 0
    simp only [add_zero] at this
    linarith
  have h2 : F (2 * Real.pi) = 0 := by
    have := hper 0
    rw [zero_add] at this
    rw [this, h0]
  rw [hlin (2 * Real.pi)] at h2
  have h1 : F 1 = 0 := by
    rcases mul_eq_zero.mp h2 with h | h
    · exact h
    · exfalso; have := Real.pi_pos; linarith
  rw [hlin θ, h1, zero_mul]

end RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum
