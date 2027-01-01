import RecognitionPhysics.Derivation.Foundation.HydrogenTrialIntegrals

/-!
# A one-electron variational energy

The equality at −1/2 combines a lower bound for every admissible
test function with an approximating family of trials. The kinetic
and potential coefficients are fixed in this problem.
-/

namespace RecognitionPhysics.Derivation.Foundation.HydrogenUpperBound

open MeasureTheory AtomicForms HydrogenTrial HydrogenTrialIntegrals HydrogenLowerBound
open VariationalGround Filter Topology intervalIntegral

noncomputable section

theorem IN_eq (R : ℝ) :
    ∫ y in (0 : ℝ)..R, y ^ 2 * (Real.exp (-y) - Real.exp (-R)) ^ 2 =
      (1 / 4 - Real.exp (-2 * R) * (R ^ 2 / 2 + R / 2 + 1 / 4)) -
        2 * Real.exp (-R) * (2 - Real.exp (-R) * (R ^ 2 + 2 * R + 2)) +
          Real.exp (-R) ^ 2 * (R ^ 3 / 3) := by
  have hpt : (fun y : ℝ => y ^ 2 * (Real.exp (-y) - Real.exp (-R)) ^ 2) =
      fun y => (y ^ 2 * Real.exp (-2 * y) - (2 * Real.exp (-R)) * (y ^ 2 * Real.exp (-y))) +
        Real.exp (-R) ^ 2 * y ^ 2 := by
    funext y
    have : Real.exp (-2 * y) = Real.exp (-y) ^ 2 := by
      rw [← Real.exp_nat_mul]; ring_nf
    rw [this]
    ring
  rw [hpt, intervalIntegral.integral_add, intervalIntegral.integral_sub,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, IT_eq, J2_eq,
    integral_pow]
  · ring
  all_goals exact (by fun_prop : Continuous _).intervalIntegrable _ _

theorem IV_eq (R : ℝ) :
    ∫ y in (0 : ℝ)..R, y * (Real.exp (-y) - Real.exp (-R)) ^ 2 =
      (1 / 4 - Real.exp (-2 * R) * (R / 2 + 1 / 4)) -
        2 * Real.exp (-R) * (1 - Real.exp (-R) * (R + 1)) + Real.exp (-R) ^ 2 * (R ^ 2 / 2) := by
  have hpt : (fun y : ℝ => y * (Real.exp (-y) - Real.exp (-R)) ^ 2) =
      fun y => (y * Real.exp (-2 * y) - (2 * Real.exp (-R)) * (y * Real.exp (-y))) +
        Real.exp (-R) ^ 2 * y ^ 1 := by
    funext y
    have : Real.exp (-2 * y) = Real.exp (-y) ^ 2 := by
      rw [← Real.exp_nat_mul]; ring_nf
    rw [this]
    ring
  rw [hpt, intervalIntegral.integral_add, intervalIntegral.integral_sub,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, IT1_eq, J1_eq,
    integral_pow]
  · ring
  all_goals exact (by fun_prop : Continuous _).intervalIntegrable _ _

def IT (R : ℝ) : ℝ := ∫ y in (0 : ℝ)..R, y ^ 2 * Real.exp (-2 * y)
def IN (R : ℝ) : ℝ := ∫ y in (0 : ℝ)..R, y ^ 2 * (Real.exp (-y) - Real.exp (-R)) ^ 2
def IV (R : ℝ) : ℝ := ∫ y in (0 : ℝ)..R, y * (Real.exp (-y) - Real.exp (-R)) ^ 2

theorem rayleigh_trial {R : ℝ} (hR : 0 < R) :
    rayleigh (oneElectronProblem (1 / 2) 1 1) (trial R) = ((1 / 2) * IT R - IV R) / IN R := by
  unfold rayleigh
  simp only [oneElectronProblem, oneElectronEnergy, normSq, integ]
  rw [kin_trial hR, pot_trial hR, norm_trial hR]
  have hK := Kc_pos
  unfold IT IN IV
  field_simp
  try ring

theorem u_tendsto : Tendsto (fun R : ℝ => Real.exp (-R)) atTop (𝓝 0) := by
  have := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0
  simpa using this

theorem uRk_tendsto (k : ℕ) : Tendsto (fun R : ℝ => Real.exp (-R) * R ^ k) atTop (𝓝 0) := by
  have := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k
  refine this.congr fun R => ?_
  ring

theorem u2Rk_tendsto (k : ℕ) : Tendsto (fun R : ℝ => Real.exp (-R) ^ 2 * R ^ k) atTop (𝓝 0) := by
  have h := u_tendsto.mul (uRk_tendsto k)
  simp only [zero_mul] at h
  refine h.congr fun R => ?_
  ring

theorem exp2 (R : ℝ) : Real.exp (-2 * R) = Real.exp (-R) ^ 2 := by
  rw [← Real.exp_nat_mul]; ring_nf

theorem IT_tendsto : Tendsto IT atTop (𝓝 (1 / 4)) := by
  have h : Tendsto (fun R : ℝ => 1 / 4 - ((1 / 2) * (Real.exp (-R) ^ 2 * R ^ 2) +
      (1 / 2) * (Real.exp (-R) ^ 2 * R ^ 1) + (1 / 4) * (Real.exp (-R) ^ 2 * R ^ 0)))
      atTop (𝓝 (1 / 4 - ((1 / 2) * 0 + (1 / 2) * 0 + (1 / 4) * 0))) :=
    tendsto_const_nhds.sub ((((u2Rk_tendsto 2).const_mul _).add ((u2Rk_tendsto 1).const_mul _)).add
      ((u2Rk_tendsto 0).const_mul _))
  simp only [mul_zero, add_zero, sub_zero] at h
  refine h.congr fun R => ?_
  unfold IT
  rw [IT_eq, exp2]
  ring

theorem IN_tendsto : Tendsto IN atTop (𝓝 (1 / 4)) := by
  have h : Tendsto (fun R : ℝ => 1 / 4 - ((1 / 2) * (Real.exp (-R) ^ 2 * R ^ 2) +
      (1 / 2) * (Real.exp (-R) ^ 2 * R ^ 1) + (1 / 4) * (Real.exp (-R) ^ 2 * R ^ 0)) -
      (4 * (Real.exp (-R) * R ^ 0) - 2 * ((Real.exp (-R) ^ 2 * R ^ 2) +
        2 * (Real.exp (-R) ^ 2 * R ^ 1) + 2 * (Real.exp (-R) ^ 2 * R ^ 0))) +
      (1 / 3) * (Real.exp (-R) ^ 2 * R ^ 3))
      atTop (𝓝 (1 / 4 - ((1 / 2) * 0 + (1 / 2) * 0 + (1 / 4) * 0) -
        (4 * 0 - 2 * (0 + 2 * 0 + 2 * 0)) + (1 / 3) * 0)) :=
    ((tendsto_const_nhds.sub ((((u2Rk_tendsto 2).const_mul _).add
      ((u2Rk_tendsto 1).const_mul _)).add ((u2Rk_tendsto 0).const_mul _))).sub
      (((uRk_tendsto 0).const_mul _).sub (((u2Rk_tendsto 2).add
        ((u2Rk_tendsto 1).const_mul _)).add ((u2Rk_tendsto 0).const_mul _) |>.const_mul _))).add
      ((u2Rk_tendsto 3).const_mul _)
  simp only [mul_zero, add_zero, sub_zero, zero_add] at h
  refine h.congr fun R => ?_
  unfold IN
  rw [IN_eq, exp2]
  ring

theorem IV_tendsto : Tendsto IV atTop (𝓝 (1 / 4)) := by
  have h : Tendsto (fun R : ℝ => 1 / 4 - ((1 / 2) * (Real.exp (-R) ^ 2 * R ^ 1) +
      (1 / 4) * (Real.exp (-R) ^ 2 * R ^ 0)) -
      (2 * (Real.exp (-R) * R ^ 0) - 2 * ((Real.exp (-R) ^ 2 * R ^ 1) +
        (Real.exp (-R) ^ 2 * R ^ 0))) + (1 / 2) * (Real.exp (-R) ^ 2 * R ^ 2))
      atTop (𝓝 (1 / 4 - ((1 / 2) * 0 + (1 / 4) * 0) - (2 * 0 - 2 * (0 + 0)) + (1 / 2) * 0)) :=
    ((tendsto_const_nhds.sub (((u2Rk_tendsto 1).const_mul _).add
      ((u2Rk_tendsto 0).const_mul _))).sub (((uRk_tendsto 0).const_mul _).sub
        (((u2Rk_tendsto 1).add (u2Rk_tendsto 0)).const_mul _))).add ((u2Rk_tendsto 2).const_mul _)
  simp only [mul_zero, add_zero, sub_zero, zero_add] at h
  refine h.congr fun R => ?_
  unfold IV
  rw [IV_eq, exp2]
  ring

theorem rayleigh_trial_tendsto :
    Tendsto (fun R : ℝ => ((1 / 2) * IT R - IV R) / IN R) atTop (𝓝 (-(1 / 2))) := by
  have h := ((IT_tendsto.const_mul (1 / 2)).sub IV_tendsto).div IN_tendsto (by norm_num)
  convert h using 2
  norm_num

theorem hydrogen_bounded_below : BoundedBelow (oneElectronProblem (1 / 2) 1 1) := by
  refine ⟨-(1 / 2), ?_⟩
  rintro _ ⟨φ, hφ, rfl⟩
  have hN := normSq_pos hφ
  have hlow := hydrogen_form_lower hφ
  unfold rayleigh
  simp only [oneElectronProblem]
  rw [le_div_iff₀ hN]
  unfold oneElectronEnergy normSq integ
  linarith

theorem hydrogen_ground_le : groundEnergy (oneElectronProblem (1 / 2) 1 1) ≤ -(1 / 2) := by
  apply ge_of_tendsto rayleigh_trial_tendsto
  filter_upwards [eventually_gt_atTop 0] with R hR
  rw [← rayleigh_trial hR]
  exact ground_le (oneElectronProblem (1 / 2) 1 1) hydrogen_bounded_below (trial_admissible hR)

theorem hydrogen_ground_eq : groundEnergy (oneElectronProblem (1 / 2) 1 1) = -(1 / 2) :=
  le_antisymm hydrogen_ground_le hydrogen_ground_ge

end

end RecognitionPhysics.Derivation.Foundation.HydrogenUpperBound
