import RecognitionPhysics.Derivation.Constants.ScaleReconstruction

namespace RecognitionPhysics.Derivation.Constants.NormalizationCalibration

open Derivation Dimensions RSNativeUnits CalibrationIdentification CalibrationInvariants

noncomputable section

def action (a : ExternalCalibration) := factor dim_hbar a

def gravitation (a : ExternalCalibration) := factor dim_G a

theorem action_eq (a : ExternalCalibration) :
    action a = a.joules_per_coh * a.seconds_per_tick := by
  have hs := a.seconds_pos
  norm_num [action, factor, scale, dim_hbar, meters_forced]
  field_simp
  ring

theorem gravitation_eq (a : ExternalCalibration) :
    gravitation a = c_codata ^ 5 * a.seconds_per_tick / a.joules_per_coh := by
  have hs := a.seconds_pos
  have he := a.joules_pos
  norm_num [gravitation, factor, scale, dim_G, meters_forced, c_codata]
  field_simp
  norm_num

theorem product_identity (a : ExternalCalibration) :
    action a * gravitation a = c_codata ^ 5 * a.seconds_per_tick ^ 2 := by
  have he := a.joules_pos
  rw [action_eq, gravitation_eq]
  field_simp

theorem unique_calibration {h g : ℝ} (hh : 0 < h) (hg : 0 < g) :
    ∃! a : ExternalCalibration, action a = h ∧ gravitation a = g := by
  have hc := c_codata_pos
  let t := Real.sqrt (h * g / c_codata ^ 5)
  have ht : 0 < t := by unfold t; positivity
  have ht2 : c_codata ^ 5 * t ^ 2 = h * g := by
    rw [show t ^ 2 = h * g / c_codata ^ 5 from Real.sq_sqrt (by positivity)]
    field_simp
  let a := calibrated t (h / t) ht (div_pos hh ht)
  have ha : action a = h := by
    rw [action_eq]
    exact div_mul_cancel₀ h ht.ne.symm
  have hprod : action a * gravitation a = h * g := (product_identity a).trans ht2
  rw [ha] at hprod
  refine ⟨a, ⟨ha, mul_left_cancel₀ hh.ne.symm hprod⟩, ?_⟩
  rintro b ⟨hbh, hbg⟩
  have hb := (product_identity b).symm
  rw [hbh, hbg, ← ht2] at hb
  have hbt : b.seconds_per_tick = t :=
    (sq_eq_sq₀ b.seconds_pos.le ht.le).mp (mul_left_cancel₀ (pow_ne_zero 5 hc.ne.symm) hb)
  apply calibration_ext hbt
  rw [action_eq, hbt] at hbh
  exact (eq_div_iff ht.ne.symm).mpr hbh

theorem canonical_product : Real.pi * (c_codata ^ 5 * Derivation.tau0 ^ 2) =
    hbar_codata * G_codata := by
  have hc := c_codata_pos
  have hp := Real.pi_pos
  rw [tau0_sq_eq]
  field_simp

theorem canonical_tick_iff (a : ExternalCalibration) :
    a.seconds_per_tick = Derivation.tau0 ↔
      Real.pi * (action a * gravitation a) = hbar_codata * G_codata := by
  rw [product_identity, ← canonical_product, mul_right_inj' Real.pi_pos.ne.symm,
    mul_right_inj' (pow_ne_zero 5 c_codata_ne_zero)]
  exact (sq_eq_sq₀ a.seconds_pos.le Derivation.tau0_pos.le).symm

theorem normalized_tick_iff {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    (∃! a : ExternalCalibration, a.seconds_per_tick = Derivation.tau0 ∧
      α * action a = hbar_codata ∧ β * gravitation a = G_codata) ↔ α * β = Real.pi := by
  constructor
  · rintro ⟨a, ⟨ht, ha, hg⟩, _⟩
    have hp : 0 < action a * gravitation a :=
      mul_pos (factor_pos dim_hbar a) (factor_pos dim_G a)
    apply mul_right_cancel₀ hp.ne.symm
    rw [(canonical_tick_iff a).mp ht, ← ha, ← hg]
    ring
  · intro hab
    obtain ⟨a, ⟨ha, hg⟩, huniq⟩ := unique_calibration (div_pos hbar_codata_pos hα)
      (div_pos G_codata_pos hβ)
    have hra : α * action a = hbar_codata := (mul_comm ..).trans ((eq_div_iff hα.ne.symm).mp ha)
    have hrg : β * gravitation a = G_codata := (mul_comm ..).trans ((eq_div_iff hβ.ne.symm).mp hg)
    refine ⟨a, ⟨?_, hra, hrg⟩, ?_⟩
    · rw [canonical_tick_iff, ← hab, ← hra, ← hrg]
      ring
    · rintro b ⟨_, hba, hbg⟩
      apply huniq
      rw [eq_div_iff hα.ne.symm, eq_div_iff hβ.ne.symm, mul_comm, mul_comm (gravitation b)]
      exact ⟨hba, hbg⟩

theorem unit_system_eq_iff (u : RSUnitSystem) :
    u = canonicalUnits ↔ u.τ = Derivation.tau0 := by
  constructor
  · rintro rfl
    rfl
  · intro ht
    have hl : u.ℓ = canonicalUnits.ℓ := by
      rw [← u.consistency, ht]
      rfl
    have hp : u.φ_val = canonicalUnits.φ_val := u.φ_eq.trans canonicalUnits.φ_eq.symm
    change u.τ = canonicalUnits.τ at ht
    cases u
    unfold canonicalUnits at *
    congr

theorem action_reconstruction_iff (u : RSUnitSystem) :
    hbar_derived u.τ G_codata c_codata = hbar_codata ↔ u = canonicalUnits := by
  rw [unit_system_eq_iff, hbar_derived, div_eq_iff G_codata_ne_zero, ← canonical_product, mul_assoc,
    mul_right_inj' Real.pi_pos.ne.symm, mul_right_inj' (pow_ne_zero 5 c_codata_ne_zero)]
  exact sq_eq_sq₀ u.τ_pos.le Derivation.tau0_pos.le

theorem gravity_reconstruction_iff (u : RSUnitSystem) :
    G_derived u.τ hbar_codata c_codata = G_codata ↔ u = canonicalUnits := by
  rw [unit_system_eq_iff, G_derived, div_eq_iff hbar_codata_ne_zero, mul_comm G_codata,
    ← canonical_product, mul_assoc, mul_right_inj' Real.pi_pos.ne.symm,
    mul_right_inj' (pow_ne_zero 5 c_codata_ne_zero)]
  exact sq_eq_sq₀ u.τ_pos.le Derivation.tau0_pos.le

end

end RecognitionPhysics.Derivation.Constants.NormalizationCalibration
