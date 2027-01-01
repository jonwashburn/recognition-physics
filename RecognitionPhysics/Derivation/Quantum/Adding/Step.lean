import Mathlib
import RecognitionPhysics.Derivation.Quantum.Adding.Value
import RecognitionPhysics.Quantum.OpenPosting.Basic

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Quantum.Adding

noncomputable def stepCount {ι : Type*} (T : (ι → ℂ) → (ι → ℂ)) (k : ι) : (ι → ℂ) × ℂ → ℝ :=
  laterCount (fun x => T x k) 1 1

theorem step_is_linear {ι : Type*} {T : (ι → ℂ) → (ι → ℂ)}
    (h : ∀ k, FarEndBlind (stepCount T k) ∧ CommonTurnUnseen (stepCount T k) ∧ NothingWrittenOnTheWay (stepCount T k)) :
    ∃ L : (ι → ℂ) →ₗ[ℂ] (ι → ℂ), ∀ x, T x = L x := by
  have hk : ∀ k, ∃ ℓ : (ι → ℂ) →ₗ[ℂ] ℂ, ∀ x, T x k = ℓ x := by
    intro k
    obtain ⟨hF, hT, hW⟩ := h k
    exact value_is_linear one_ne_zero one_ne_zero hF hT hW
  choose ℓ hℓ using hk
  refine ⟨LinearMap.pi ℓ, fun x => ?_⟩
  funext k
  rw [LinearMap.pi_apply, hℓ k x]

noncomputable def postingCount2 (x : Fin 2 → ℂ) : ℝ := Complex.normSq (x 0) + Complex.normSq (x 1)

noncomputable def countStep (c : ℝ → ℝ) (x : Fin 2 → ℂ) : Fin 2 → ℂ :=
  ![x 0, Complex.exp (((-c (postingCount2 x)) : ℝ) * Complex.I) * x 1]

theorem polar_one (θ r s : ℝ) :
    Complex.normSq (Complex.exp ((θ : ℂ) * Complex.I) * (r : ℂ) + (s : ℂ)) = r ^ 2 + s ^ 2 + 2 * r * s * Real.cos θ := by
  have h := RecognitionPhysics.Quantum.OpenPosting.two_paths_polar r s θ 0
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, sub_zero] at h
  rw [mul_comm]
  exact h

theorem countStep_signals {c : ℝ → ℝ} (hc : Real.cos (c 1) ≠ Real.cos (c 2)) :
    ¬ FarEndBlind (stepCount (countStep c) 1) := by
  intro hF
  set h : ℝ := (Real.sqrt 2)⁻¹
  have hh : h ^ 2 = 1 / 2 := by
    simp only [h]
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
  have hhR : halfRoot = (h : ℂ) := rfl
  have key := hF ((![0, 1] : Fin 2 → ℂ), (0 : ℂ)) ((![0, 1] : Fin 2 → ℂ), (1 : ℂ))

  have e1 : stepCount (countStep c) 1 ((![0, 1] : Fin 2 → ℂ), (0 : ℂ)) = 1 := by
    simp [stepCount, laterCount, countStep, postingCount2]
    rw [show -((c 1 : ℂ) * Complex.I) = ((-c 1 : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.normSq_eq_norm_sq,
      Complex.norm_exp_ofReal_mul_I]
    norm_num
  have e2 : stepCount (countStep c) 1 ((![0, 1] : Fin 2 → ℂ), (1 : ℂ)) = 2 + 2 * Real.cos (c 1) := by
    have := polar_one (-c 1) 1 1
    simp only [Complex.ofReal_one, mul_one, one_pow] at this
    simp [stepCount, laterCount, countStep, postingCount2]
    rw [show -((c 1 : ℂ) * Complex.I) = ((-c 1 : ℝ) : ℂ) * Complex.I by push_cast; ring, this, Real.cos_neg]
    ring
  have e3 : stepCount (countStep c) 1 (halfRoot • (((![0, 1] : Fin 2 → ℂ), (0 : ℂ)) + ((![0, 1] : Fin 2 → ℂ), (1 : ℂ)))) =
      5 / 2 + 2 * Real.cos (c 2) := by
    have hN : postingCount2 (halfRoot • ((![0, 1] : Fin 2 → ℂ) + ![0, 1])) = 2 := by
      have h4 : Complex.normSq (1 + 1 : ℂ) = 4 := by norm_num [Complex.normSq_apply]
      simp [postingCount2, hhR, Complex.normSq_mul, Complex.normSq_ofReal]
      nlinarith [hh, h4]
    have := polar_one (-c 2) (2 * h) h
    have hv : (countStep c (halfRoot • ((![0, 1] : Fin 2 → ℂ) + ![0, 1]))) 1 =
        Complex.exp (((-c 2 : ℝ) : ℂ) * Complex.I) * ((2 * h : ℝ) : ℂ) := by
      simp only [countStep, hN, Matrix.cons_val_one]
      simp [hhR]
      ring
    simp only [stepCount, laterCount, Prod.smul_mk, Prod.mk_add_mk, one_mul, hv]
    have hy : halfRoot • ((0 : ℂ) + 1) = ((h : ℝ) : ℂ) := by rw [hhR]; simp
    rw [hy, this, Real.cos_neg]
    have e : (2 * h) ^ 2 + h ^ 2 + 2 * (2 * h) * h * Real.cos (c 2) = 5 * h ^ 2 + 4 * h ^ 2 * Real.cos (c 2) := by ring
    rw [e, hh]
    ring
  have e4 : stepCount (countStep c) 1 (halfRoot • (((![0, 1] : Fin 2 → ℂ), (0 : ℂ)) - ((![0, 1] : Fin 2 → ℂ), (1 : ℂ)))) =
      1 / 2 := by
    have hz : (![0, 1] : Fin 2 → ℂ) - ![0, 1] = 0 := sub_self _
    simp only [stepCount, laterCount, Prod.smul_mk, Prod.mk_sub_mk, hz, smul_zero, one_mul]
    have hv : (countStep c 0) 1 = 0 := by simp [countStep]
    rw [hv, zero_add, hhR, zero_sub, smul_neg, Complex.normSq_neg, smul_eq_mul, mul_one, Complex.normSq_ofReal]
    nlinarith [hh]
  rw [e1, e2, e3, e4] at key
  apply hc
  linarith

end RecognitionPhysics.Derivation.Quantum.Adding
