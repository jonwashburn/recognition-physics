import RecognitionPhysics.Derivation.Constants.Derivation
import RecognitionPhysics.Derivation.Constants.CalibrationInvariants

namespace RecognitionPhysics.Derivation.Constants.ScaleReconstruction

open Derivation Dimensions CalibrationInvariants

noncomputable section

def baseScales (c h g : ℝ) : ℝ × ℝ × ℝ :=
  (Real.sqrt (h * g / c ^ 3), Real.sqrt (h * g / c ^ 5), Real.sqrt (h * c / g))

def Matches (c h g : ℝ) (s : ℝ × ℝ × ℝ) : Prop :=
  let l := s.1
  let t := s.2.1
  let m := s.2.2
  0 < l ∧ 0 < t ∧ 0 < m ∧ l / t = c ∧ m * l ^ 2 / t = h ∧ l ^ 3 / (m * t ^ 2) = g

theorem matches_dimensions (c h g l t m : ℝ) :
    Matches c h g (l, t, m) ↔
      0 < l ∧ 0 < t ∧ 0 < m ∧ scale dim_c l t m = c ∧
      scale dim_hbar l t m = h ∧ scale dim_G l t m = g := by
  simp only [Matches, dim_c, dim_hbar, dim_G, scale, zpow_zero, zpow_one, zpow_neg, mul_one]
  norm_num [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
  intros
  rfl

theorem scales_of_readings {l t m : ℝ} (hl : 0 < l) (ht : 0 < t) (hm : 0 < m) :
    baseScales (l / t) (m * l ^ 2 / t) (l ^ 3 / (m * t ^ 2)) = (l, t, m) := by
  have hl2 : m * l ^ 2 / t * (l ^ 3 / (m * t ^ 2)) / (l / t) ^ 3 = l ^ 2 := by
    field_simp
  have ht2 : m * l ^ 2 / t * (l ^ 3 / (m * t ^ 2)) / (l / t) ^ 5 = t ^ 2 := by
    field_simp
  have hm2 : m * l ^ 2 / t * (l / t) / (l ^ 3 / (m * t ^ 2)) = m ^ 2 := by
    field_simp
  rw [baseScales, hl2, ht2, hm2, Real.sqrt_sq hl.le, Real.sqrt_sq ht.le, Real.sqrt_sq hm.le]

theorem readings_of_scales {c h g : ℝ} (hc : 0 < c) (hh : 0 < h) (hg : 0 < g) :
    Matches c h g (baseScales c h g) := by
  have hl : 0 < h * g / c ^ 3 := by positivity
  have ht : 0 < h * g / c ^ 5 := by positivity
  have hm : 0 < h * c / g := by positivity
  refine ⟨Real.sqrt_pos.mpr hl, Real.sqrt_pos.mpr ht, Real.sqrt_pos.mpr hm, ?_, ?_, ?_⟩
  · dsimp only [baseScales]
    apply (sq_eq_sq₀ (by positivity) hc.le).mp
    rw [div_pow, Real.sq_sqrt hl.le, Real.sq_sqrt ht.le]
    field_simp
  · dsimp only [baseScales]
    apply (sq_eq_sq₀ (by positivity) hh.le).mp
    rw [div_pow, mul_pow, Real.sq_sqrt hm.le, Real.sq_sqrt hl.le, Real.sq_sqrt ht.le]
    field_simp
  · dsimp only [baseScales]
    apply (sq_eq_sq₀ (by positivity) hg.le).mp
    rw [div_pow, mul_pow, ← pow_mul, Nat.mul_comm 3 2, pow_mul, Real.sq_sqrt hl.le,
      Real.sq_sqrt hm.le, Real.sq_sqrt ht.le]
    field_simp

theorem matches_iff {c h g : ℝ} (hc : 0 < c) (hh : 0 < h) (hg : 0 < g)
    (s : ℝ × ℝ × ℝ) : Matches c h g s ↔ s = baseScales c h g := by
  constructor
  · rcases s with ⟨l, t, m⟩
    simp only [Matches]
    rintro ⟨hl, ht, hm, rfl, rfl, rfl⟩
    exact (scales_of_readings hl ht hm).symm
  · rintro rfl
    exact readings_of_scales hc hh hg

theorem unique_scales {c h g : ℝ} (hc : 0 < c) (hh : 0 < h) (hg : 0 < g) :
    ∃! s, Matches c h g s :=
  ⟨baseScales c h g, readings_of_scales hc hh hg, fun _ H => (matches_iff hc hh hg _).mp H⟩

theorem prescribed_inputs_iff (s : ℝ × ℝ × ℝ) :
    Matches c_codata hbar_codata G_codata s ↔ s = (planck_length, planck_time, planck_mass) :=
  matches_iff c_codata_pos hbar_codata_pos G_codata_pos s

theorem tick_strictly_shorter : Derivation.tau0 < planck_time := by
  rw [tau0_planck_relation]
  have hp : 1 < Real.sqrt Real.pi := by
    nlinarith [Real.sqrt_nonneg Real.pi, Real.sq_sqrt Real.pi_pos.le, Real.pi_gt_three]
  exact div_lt_self planck_time_pos hp

theorem canonical_tick_excludes_unscaled_match (l m : ℝ) :
    ¬ Matches c_codata hbar_codata G_codata (l, canonicalUnits.τ, m) := by
  intro h
  exact tick_strictly_shorter.ne (congrArg (fun s => s.2.1) ((prescribed_inputs_iff _).mp h))

end

end RecognitionPhysics.Derivation.Constants.ScaleReconstruction
