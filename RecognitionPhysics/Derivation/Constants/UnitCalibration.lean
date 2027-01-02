import RecognitionPhysics.Derivation.Constants.UnitSign
import RecognitionPhysics.Derivation.Constants.CalibrationInvariants

namespace RecognitionPhysics.Derivation.Constants.UnitCalibration

noncomputable section

open UnitTable UnitEquivalence UnitSign Dimensions CalibrationInvariants CalibrationIdentification RSNativeUnits

variable {I : Type}

def free (d : Dimension) : Fin 3 → ℤ := ![d.L, d.T, d.M]

def fixed (d : Dimension) : Fin 2 → ℤ := ![d.L + d.T, d.M]

theorem free_scale (d : Dimension) (u : Positive (Fin 3)) :
    monomial (free d) u = scale d (u 0).val (u 1).val (u 2).val := by
  simp [monomial, free, Fin.prod_univ_succ, scale, mul_assoc]

theorem free_iff (d : I → Dimension) (x y : I → ℝ) :
    SignedEquivalent (free ∘ d) x y ↔
      ∃ l t m : ℝ, 0 < l ∧ 0 < t ∧ 0 < m ∧ ∀ i, y i = x i * scale (d i) l t m := by
  constructor
  · rintro ⟨u, h⟩
    refine ⟨_, _, _, (u 0).property, (u 1).property, (u 2).property, fun i => ?_⟩
    simpa only [Function.comp_apply, free_scale] using h i
  · rintro ⟨l, t, m, hl, ht, hm, h⟩
    refine ⟨![⟨l, hl⟩, ⟨t, ht⟩, ⟨m, hm⟩], fun i => ?_⟩
    rw [Function.comp_apply, free_scale]
    exact h i

def relative (a b : ExternalCalibration) : Positive (Fin 2) :=
  ![⟨b.seconds_per_tick / a.seconds_per_tick, div_pos b.seconds_pos a.seconds_pos⟩,
    ⟨b.joules_per_coh / a.joules_per_coh, div_pos b.joules_pos a.joules_pos⟩]

theorem relative_surjective (a : ExternalCalibration) : Function.Surjective (relative a) := by
  intro u
  refine ⟨calibrated _ _ (mul_pos (u 0).property a.seconds_pos)
    (mul_pos (u 1).property a.joules_pos), ?_⟩
  funext k
  apply Subtype.ext
  fin_cases k <;> simp [relative, calibrated, a.seconds_pos.ne.symm, a.joules_pos.ne.symm]

theorem factor_ratio (d : Dimension) (a b : ExternalCalibration) :
    factor d b = factor d a * monomial (fixed d) (relative a b) := by
  rw [factor_split, factor_split]
  simp [monomial, fixed, relative, Fin.prod_univ_succ, div_zpow]
  have hs := a.seconds_pos.ne.symm
  have he := a.joules_pos.ne.symm
  field_simp

/-- The reference calibration may be chosen in advance. No entry gets its own calibration. -/
theorem fixed_iff (d : I → Dimension) (x y : I → ℝ) (a : ExternalCalibration) :
    SignedEquivalent (fixed ∘ d) x y ↔
      ∃ b : ExternalCalibration, ∀ i, y i * factor (d i) a = x i * factor (d i) b := by
  constructor
  · rintro ⟨u, h⟩
    obtain ⟨b, rfl⟩ := relative_surjective a u
    refine ⟨b, fun i => ?_⟩
    rw [factor_ratio (d i) a b, h i, Function.comp_apply]
    ring
  · rintro ⟨b, h⟩
    refine ⟨relative a b, fun i => ?_⟩
    apply mul_right_cancel₀ (factor_pos (d i) a).ne.symm
    rw [h, factor_ratio (d i) a b, Function.comp_apply]
    ring

variable [Fintype I]

theorem free_balance (d : I → Dimension) (z : I → ℤ) :
    Balanced (free ∘ d) z ↔
      (∑ i, z i * (d i).L) = 0 ∧ (∑ i, z i * (d i).T) = 0 ∧ (∑ i, z i * (d i).M) = 0 := by
  constructor
  · exact fun h => ⟨h 0, h 1, h 2⟩
  · rintro ⟨hL, hT, hM⟩ k
    fin_cases k
    · exact hL
    · exact hT
    · exact hM

theorem fixed_balance (d : I → Dimension) (z : I → ℤ) :
    Balanced (fixed ∘ d) z ↔
      (∑ i, z i * ((d i).L + (d i).T)) = 0 ∧ (∑ i, z i * (d i).M) = 0 := by
  constructor
  · exact fun h => ⟨h 0, h 1⟩
  · rintro ⟨hS, hE⟩ k
    fin_cases k
    · exact hS
    · exact hE

end

end RecognitionPhysics.Derivation.Constants.UnitCalibration
