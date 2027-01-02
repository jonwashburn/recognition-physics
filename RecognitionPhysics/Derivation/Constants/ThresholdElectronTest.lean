import RecognitionPhysics.Derivation.Constants.ThresholdMassSelection
import RecognitionPhysics.Derivation.Constants.ElectronRungExclusion

/-! # The supplied electron comparison under alternative threshold readings

The mass inputs, integer exponents and reference interval here are the
public ones. Only the native length in the gravity coefficient can change.
All comparisons for a proposed length use the same gravity coefficient.
-/

namespace RecognitionPhysics.Derivation.Constants.RecognitionLength

open RSNativeUnits JointCalibration NativeScaleCompatibility ElectronGravityInvariant
open Derivation

noncomputable section

variable {H : Type*} [AddCommGroup H]

open ElectronRung ElectronRungExclusion ExternalAnchors NormalizationCalibration

theorem supplied_interval :
    1.7516e-45 < coupling G_codata electron_mass_kg hbar_codata c_codata ∧
    coupling G_codata electron_mass_kg hbar_codata c_codata < 1.7520e-45 := by
  apply reference_interval (g := G_SI) (h := hbar_SI)
  · norm_num [within3Sigma,withinSigma,G_SI_uncertainty]
  · exact le_rfl
  linarith [reduced_action_rounding.1]

/-- Over the whole supplied open interval, these and only these integer
powers reach the comparison with a gravity factor in (1/4,1]. -/
theorem ratio_candidates {x : ℝ} (hl : 1.7516e-45 < x) (hu : x < 1.7520e-45) (r : ℤ) :
    rungCoupling r / 4 < x ∧ x ≤ rungCoupling r ↔ r = -106 ∨ r = -105 := by
  obtain ⟨a,b,c⟩ := adjacent_intervals
  have k : rungCoupling (-105) = rungCoupling (-106) * phi^2 := by
    rw [rung_formula,rung_formula,
      show (-105 : ℤ) + -105 = (-106 + -106) + (↑(2:ℕ) : ℤ) by norm_num,
      zpow_add₀ phi_ne_zero,zpow_natCast]
    ring
  have j : rungCoupling (-104) = rungCoupling (-105) * phi^2 := by
    rw [rung_formula,rung_formula,
      show (-104 : ℤ) + -104 = (-105 + -105) + (↑(2:ℕ) : ℤ) by norm_num,
      zpow_add₀ phi_ne_zero,zpow_natCast]
    ring
  obtain ⟨u,v⟩ := PhiLadder.phi_bracket_tight
  have p : 2 < phi^2 := by nlinarith
  have q : phi^2 < 3 := by nlinarith
  have s : 2 * rungCoupling (-106) < rungCoupling (-105) := by
    rw [k,mul_comm]
    exact mul_lt_mul_of_pos_left p (by linarith)
  have t : rungCoupling (-105) < 3 * rungCoupling (-106) := by
    rw [k,mul_comm _ (rungCoupling (-106))]
    exact mul_lt_mul_of_pos_left q (by linarith)
  have w : 2 * rungCoupling (-105) < rungCoupling (-104) := by
    rw [j,mul_comm]
    exact mul_lt_mul_of_pos_left p (by linarith)
  constructor
  · rintro ⟨l,h⟩
    have h1 : -107 < r := by
      by_contra! d
      linarith [rung_increasing.monotone d]
    have h2 : r < -104 := by
      by_contra! d
      linarith [rung_increasing.monotone d]
    omega
  rintro (rfl|rfl) <;> constructor <;> linarith

theorem integer_electron_iff (r : ℤ) :
    (∃! p, ThresholdFit LambdaRecDerivation.J_bit_normalized integerLength 1
        (massOnRung E_coh r) electron_mass_kg p) ↔ r = -106 ∨ r = -105 := by
  have hm := massOnRung_pos E_coh_pos r
  have hu : 0 < electron_mass_kg := by norm_num [electron_mass_kg]
  have hp := native_coupling_pos hm
  rw [integer_mass_iff hm hu, massFactor,lt_div_iff₀ hp,div_le_iff₀ hp,one_mul,one_div,
    inv_mul_eq_div]
  exact ratio_candidates supplied_interval.1 supplied_interval.2 r

/-- The wider comparison uses exactly the two bounds of the public
electron exclusion. The native gravity coefficient is evaluated at w. -/
def ElectronBand (w : ℝ) (a : ExternalCalibration) : Prop :=
  within3Sigma (gravityAt w * gravitation a) G_SI G_SI_uncertainty ∧
  hbar_SI ≤ hbar * action a ∧ hbar * action a ≤ h_SI / (2 * Real.pi)

theorem band_of_fit {w : ℝ} {a : ExternalCalibration} (f : FitsAt w a) : ElectronBand w a := by
  rw [ElectronBand,f.1,f.2]
  refine ⟨?_,le_rfl,?_⟩
  · change within3Sigma G_SI G_SI G_SI_uncertainty
    norm_num [within3Sigma,withinSigma,G_SI_uncertainty]
  change hbar_SI ≤ h_SI / (2 * Real.pi)
  linarith [reduced_action_rounding.1]

theorem band_candidates {L M : H →+ ℝ} {e : H} {b : ℝ} {r : ℤ} {a : ExternalCalibration}
    (hb : Balanced b (L e)) (ht : ThresholdAgreement b L M) (f : ElectronBand (M e) a)
    (h : to_kg a (massOnRung E_coh r) = electron_mass_kg) : r = -106 ∨ r = -105 := by
  have k := reference_interval f.1 f.2.1 f.2.2
  rw [← h,show c_SI = c_codata from rfl,calibration_cancels] at k
  have c : coupling (gravityAt (M e)) (massOnRung E_coh r) hbar 1 =
      M e ^ 2 * rungCoupling r := by
    rw [gravity_factor,rungCoupling,coupling,coupling]
    ring
  rw [c] at k
  apply (ratio_candidates k.1 k.2 r).mp
  have p : 0 < rungCoupling r := native_coupling_pos (massOnRung_pos E_coh_pos r)
  obtain ⟨lo,hi⟩ := threshold_squares hb ht
  exact ⟨by linarith [mul_lt_mul_of_pos_right lo p], mul_le_of_le_one_left p.le hi⟩

theorem integer_band_iff (r : ℤ) :
    (∃ M a, ThresholdAgreement LambdaRecDerivation.J_bit_normalized integerLength M ∧
      ElectronBand (M 1) a ∧ to_kg a (massOnRung E_coh r) = electron_mass_kg) ↔
        r = -106 ∨ r = -105 := by
  constructor
  · rintro ⟨M,a,ht,f,h⟩
    exact band_candidates integer_balance ht f h
  intro d
  obtain ⟨⟨M,a⟩,h,_⟩ := (integer_electron_iff r).mpr d
  exact ⟨M,a,h.1,band_of_fit h.2.1,h.2.2⟩

theorem assigned_excluded {L M : H →+ ℝ} {e : H} {b : ℝ} {a : ExternalCalibration}
    (hb : Balanced b (L e)) (ht : ThresholdAgreement b L M) (f : ElectronBand (M e) a) :
    to_kg a electronAssignment ≠ electron_mass_kg := by
  intro h
  have q := band_candidates (r := 2) hb ht f h
  omega

theorem fine_excluded {L M : H →+ ℝ} {e : H} {b : ℝ} {a : ExternalCalibration}
    (hb : Balanced b (L e)) (hl : Fine L) (ht : ThresholdAgreement b L M)
    (f : ElectronBand (M e) a) (r : ℤ) :
    to_kg a (massOnRung E_coh r) ≠ electron_mass_kg := by
  have g := (gravity_forced_iff hb).mpr hl M ht
  rw [ElectronBand,g] at f
  exact no_choice_of_rung r a f.1 f.2.1 f.2.2

/-- Changing a successful exponent at the exact anchors requires
a different calibration, a different gravity coefficient and a different tick. -/
theorem distinct_fits {L M N : H →+ ℝ} {e : H} {b : ℝ} {r s : ℤ}
    {a d : ExternalCalibration} (hb : Balanced b (L e)) (ne : r ≠ s)
    (h : ThresholdFit b L e (massOnRung E_coh r) electron_mass_kg (M,a))
    (k : ThresholdFit b L e (massOnRung E_coh s) electron_mass_kg (N,d)) :
    a ≠ d ∧ gravityAt (M e) ≠ gravityAt (N e) ∧ tickRatio a ≠ tickRatio d := by
  have hm : 0 < M e := threshold_preserves hb h.1 e hb.1
  have hn : 0 < N e := threshold_preserves hb k.1 e hb.1
  have bad : a ≠ d := by
    rintro rfl
    have u : to_kg a (massOnRung E_coh r) = to_kg a (massOnRung E_coh s) :=
      h.2.2.trans k.2.2.symm
    rw [to_kg,to_kg,div_eq_div_iff (by norm_num) (by norm_num)] at u
    have j := mul_right_cancel₀ (ne_of_gt a.joules_pos)
      (mul_right_cancel₀ (show (299792458 : ℝ)^2 ≠ 0 by norm_num) u)
    exact ne (rung_increasing.injective (by rw [rungCoupling,rungCoupling,j]))
  have w : M e ≠ N e := by
    intro q
    have v : FitsAt (M e) d := by rw [q]; exact k.2.1
    exact bad ((fit_unique hm).unique h.2.1 v)
  refine ⟨bad,mt (gravity_eq_iff hm hn).mp w,?_⟩
  intro x
  have u := (triple_length_iff hm (tick_pos a)).mp ⟨a,h.2.1,rfl⟩
  have v := (triple_length_iff hn (tick_pos d)).mp ⟨d,k.2.1,rfl⟩
  rw [x] at u
  exact w (mul_right_cancel₀ (ne_of_gt (mul_pos JointCalibration.balance_pos (tick_pos d)))
    (u.trans v.symm))

end
end RecognitionPhysics.Derivation.Constants.RecognitionLength
