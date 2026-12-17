import Mathlib

/-!
# Mass ratios at a common reference scale

The published rungs are explicit inputs. The table takes a particle's mass
in units of a common scale to be φ raised to its rung minus 8 plus a
charge-dependent gap. At equal charge index the gap cancels. Between
families it remains in the ratio. No conversion to measured masses is
assumed.

The comparisons below use the numerical inputs in each table separately.
The lepton discrepancies have opposite signs. For the bosons, the stated
mixing-angle formula and the measured W/Z ratio give disjoint intervals
when squared. This arithmetic leaves the origin of those differences open.
-/

namespace RecognitionPhysics.Physics.MassTable

noncomputable section

def phi : ℝ := Real.goldenRatio

private lemma phi_lo : (1.61803395 : ℝ) < phi := by
  have h : (2.2360679 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.2360679)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  unfold phi Real.goldenRatio
  linarith

private lemma phi_hi : phi < (1.6180340 : ℝ) := by
  have h : Real.sqrt 5 < (2.2360680 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.2360680)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  unfold phi Real.goldenRatio
  linarith

private lemma phi_pos : 0 < phi := by linarith [phi_lo]

namespace MassRatiosProved

/-- With one positive common scale, only the difference of the rungs
enters the ratio. Both rungs may be negative. -/
theorem mass_ratio_from_rung_difference (r1 r2 : ℤ) (E_coh : ℝ) (hE : E_coh > 0) :
    let m1 := E_coh * phi ^ (r1 : ℝ)
    let m2 := E_coh * phi ^ (r2 : ℝ)
    m2 / m1 = phi ^ ((r2 : ℝ) - r1) := by
  dsimp only
  rw [mul_div_mul_left _ _ hE.ne', Real.rpow_sub phi_pos]

end MassRatiosProved

namespace AnchorMassRatioTable

inductive Sector | up | down | lepton | neutrino
deriving DecidableEq, Repr

inductive Fermion
| d | s | b | u | c | t | e | mu | tau | nu1 | nu2 | nu3
deriving DecidableEq, Repr, Inhabited

def sectorOf : Fermion → Sector
| .d | .s | .b => .down
| .u | .c | .t => .up
| .e | .mu | .tau => .lepton
| .nu1 | .nu2 | .nu3 => .neutrino

def tildeQ : Fermion → ℤ
| .u | .c | .t => 4
| .d | .s | .b => -2
| .e | .mu | .tau => -6
| .nu1 | .nu2 | .nu3 => 0

def ZOf (f : Fermion) : ℤ :=
  let q := tildeQ f
  match sectorOf f with
  | .up | .down => 4 + q*q + q*q*q*q
  | .lepton     =>     q*q + q*q*q*q
  | .neutrino   => 0

/-- The additive gap in the exponent is log base φ of 1 + Z/φ. -/
def gap (Z : ℤ) : ℝ := Real.log (1 + (Z : ℝ) / phi) / Real.log phi

/-- The three entries in each row are the input rungs. -/
def rung : Fermion → ℤ
| .e   => 2   | .mu  => 13  | .tau => 19
| .u   => 4   | .c   => 17  | .t   => 28
| .d   => 4   | .s   => 10  | .b   => 18
| .nu1 => 0   | .nu2 => 11  | .nu3 => 19

def M0 : ℝ := 1
@[simp] theorem M0_pos : 0 < M0 := by
  norm_num [M0]

def massAtAnchor (f : Fermion) : ℝ :=
  M0 * Real.exp (((rung f : ℝ) - 8 + gap (ZOf f)) * Real.log phi)

/-- The common scale cancels for every pair. -/
theorem general_anchor_ratio (f g : Fermion) :
    massAtAnchor f / massAtAnchor g =
    Real.exp (((rung f : ℝ) - rung g + gap (ZOf f) - gap (ZOf g)) *
              Real.log phi) := by
  unfold massAtAnchor
  have hM0 : (0 : ℝ) < M0 := M0_pos
  rw [mul_div_mul_left _ _ (ne_of_gt hM0), ← Real.exp_sub]
  congr 1
  ring

/-- Equal charge indices also cancel the gap. -/
theorem same_Z_ratio (f g : Fermion) (hZ : ZOf f = ZOf g) :
    massAtAnchor f / massAtAnchor g =
    Real.exp (((rung f : ℝ) - rung g) * Real.log phi) := by
  rw [general_anchor_ratio]
  congr 1
  rw [hZ]
  ring

def gap_down : ℝ := gap 24

def gap_up : ℝ := gap 276

def gap_lep : ℝ := gap 1332

def delta_gap_up_down : ℝ := gap_up - gap_down

def delta_gap_lep_up : ℝ := gap_lep - gap_up

def delta_gap_lep_down : ℝ := gap_lep - gap_down

theorem delta_gap_lep_down_sum :
    delta_gap_lep_down = delta_gap_lep_up + delta_gap_up_down := by
  unfold delta_gap_lep_down delta_gap_lep_up delta_gap_up_down; ring

-- Up quarks: c/u = φ^13, t/c = φ^11, t/u = φ^24
theorem up_charm_over_up : massAtAnchor .c / massAtAnchor .u =
    Real.exp ((13 : ℝ) * Real.log phi) := by
  rw [same_Z_ratio .c .u (by decide)]
  congr 1
  norm_num [rung]

theorem up_top_over_charm : massAtAnchor .t / massAtAnchor .c =
    Real.exp ((11 : ℝ) * Real.log phi) := by
  rw [same_Z_ratio .t .c (by decide)]
  congr 1
  norm_num [rung]

theorem up_top_over_up : massAtAnchor .t / massAtAnchor .u =
    Real.exp ((24 : ℝ) * Real.log phi) := by
  rw [same_Z_ratio .t .u (by decide)]
  congr 1
  norm_num [rung]

-- Down quarks: s/d = φ^6, b/s = φ^8, b/d = φ^14
theorem down_strange_over_down : massAtAnchor .s / massAtAnchor .d =
    Real.exp ((6 : ℝ) * Real.log phi) := by
  rw [same_Z_ratio .s .d (by decide)]
  congr 1
  norm_num [rung]

theorem down_bottom_over_strange : massAtAnchor .b / massAtAnchor .s =
    Real.exp ((8 : ℝ) * Real.log phi) := by
  rw [same_Z_ratio .b .s (by decide)]
  congr 1
  norm_num [rung]

theorem down_bottom_over_down : massAtAnchor .b / massAtAnchor .d =
    Real.exp ((14 : ℝ) * Real.log phi) := by
  rw [same_Z_ratio .b .d (by decide)]
  congr 1
  norm_num [rung]

-- Leptons: mu/e = φ^11, tau/mu = φ^6, tau/e = φ^17
theorem lep_muon_over_electron : massAtAnchor .mu / massAtAnchor .e =
    Real.exp ((11 : ℝ) * Real.log phi) := by
  rw [same_Z_ratio .mu .e (by decide)]
  congr 1
  norm_num [rung]

theorem lep_tau_over_muon : massAtAnchor .tau / massAtAnchor .mu =
    Real.exp ((6 : ℝ) * Real.log phi) := by
  rw [same_Z_ratio .tau .mu (by decide)]
  congr 1
  norm_num [rung]

theorem lep_tau_over_electron : massAtAnchor .tau / massAtAnchor .e =
    Real.exp ((17 : ℝ) * Real.log phi) := by
  rw [same_Z_ratio .tau .e (by decide)]
  congr 1
  norm_num [rung]

/-- The first generation has equal quark rungs. The next two differ by 7 and 10. -/
theorem gen1_up_over_down : massAtAnchor .u / massAtAnchor .d =
    Real.exp (delta_gap_up_down * Real.log phi) := by
  rw [general_anchor_ratio]
  congr 1
  unfold delta_gap_up_down gap_up gap_down
  norm_num [rung, ZOf, tildeQ, sectorOf]

theorem gen2_charm_over_strange : massAtAnchor .c / massAtAnchor .s =
    Real.exp (((7 : ℝ) + delta_gap_up_down) * Real.log phi) := by
  have hexp :
      ((rung .c : ℝ) - rung .s + gap (ZOf .c) - gap (ZOf .s)) =
        (7 : ℝ) + delta_gap_up_down := by
    unfold delta_gap_up_down gap_up gap_down
    norm_num [rung, ZOf, tildeQ, sectorOf]
    ring
  rw [general_anchor_ratio, hexp]

theorem gen3_top_over_bottom : massAtAnchor .t / massAtAnchor .b =
    Real.exp (((10 : ℝ) + delta_gap_up_down) * Real.log phi) := by
  have hexp :
      ((rung .t : ℝ) - rung .b + gap (ZOf .t) - gap (ZOf .b)) =
        (10 : ℝ) + delta_gap_up_down := by
    unfold delta_gap_up_down gap_up gap_down
    norm_num [rung, ZOf, tildeQ, sectorOf]
    ring
  rw [general_anchor_ratio, hexp]

theorem cross_sector_ratio_not_universal :
    massAtAnchor .u / massAtAnchor .d ≠ massAtAnchor .c / massAtAnchor .s := by
  rw [gen1_up_over_down, gen2_charm_over_strange]
  intro h
  have hexp := Real.exp_injective h
  have hphi : Real.log phi ≠ 0 :=
    ne_of_gt (Real.log_pos (by linarith [phi_lo]))
  have : delta_gap_up_down = 7 + delta_gap_up_down :=
    mul_right_cancel₀ hphi hexp
  linarith

structure AnchorMassRatioTableCert : Prop where
  general_ratio :
    ∀ f g : Fermion,
      massAtAnchor f / massAtAnchor g =
      Real.exp (((rung f : ℝ) - rung g + gap (ZOf f) - gap (ZOf g)) * Real.log phi)
  same_Z_pure_phi :
    ∀ f g : Fermion, ZOf f = ZOf g →
      massAtAnchor f / massAtAnchor g =
      Real.exp (((rung f : ℝ) - rung g) * Real.log phi)
  gen1_pure_gap :
    massAtAnchor .u / massAtAnchor .d =
      Real.exp (delta_gap_up_down * Real.log phi)
  gen2_has_rung_shift :
    massAtAnchor .c / massAtAnchor .s =
      Real.exp (((7 : ℝ) + delta_gap_up_down) * Real.log phi)
  gen3_has_rung_shift :
    massAtAnchor .t / massAtAnchor .b =
      Real.exp (((10 : ℝ) + delta_gap_up_down) * Real.log phi)

theorem anchorMassRatioTableCert_holds : AnchorMassRatioTableCert where
  general_ratio := general_anchor_ratio
  same_Z_pure_phi := same_Z_ratio
  gen1_pure_gap := gen1_up_over_down
  gen2_has_rung_shift := gen2_charm_over_strange
  gen3_has_rung_shift := gen3_top_over_bottom

end AnchorMassRatioTable

namespace LeptonPDGRatioAudit

/-! The inputs are the tabulated lepton masses in MeV. -/

def m_e_PDG : ℝ := 0.51099895
def m_mu_PDG : ℝ := 105.6583755
def m_tau_PDG : ℝ := 1776.86

def PDG_ratio_mu_e : ℝ := m_mu_PDG / m_e_PDG
def PDG_ratio_tau_mu : ℝ := m_tau_PDG / m_mu_PDG
def PDG_ratio_tau_e : ℝ := m_tau_PDG / m_e_PDG

/-! ## PDG ratio bounds -/

theorem PDG_ratio_mu_e_bounds :
    (206.7 : ℝ) < PDG_ratio_mu_e ∧ PDG_ratio_mu_e < (206.8 : ℝ) := by
  unfold PDG_ratio_mu_e m_mu_PDG m_e_PDG
  constructor
  · rw [lt_div_iff₀ (by norm_num : (0:ℝ) < 0.51099895)]; norm_num
  · rw [div_lt_iff₀ (by norm_num : (0:ℝ) < 0.51099895)]; norm_num

theorem PDG_ratio_tau_mu_bounds :
    (16.81 : ℝ) < PDG_ratio_tau_mu ∧ PDG_ratio_tau_mu < (16.83 : ℝ) := by
  unfold PDG_ratio_tau_mu m_tau_PDG m_mu_PDG
  constructor
  · rw [lt_div_iff₀ (by norm_num : (0:ℝ) < 105.6583755)]; norm_num
  · rw [div_lt_iff₀ (by norm_num : (0:ℝ) < 105.6583755)]; norm_num

theorem PDG_ratio_tau_e_bounds :
    (3477 : ℝ) < PDG_ratio_tau_e ∧ PDG_ratio_tau_e < (3478 : ℝ) := by
  unfold PDG_ratio_tau_e m_tau_PDG m_e_PDG
  constructor
  · rw [lt_div_iff₀ (by norm_num : (0:ℝ) < 0.51099895)]; norm_num
  · rw [div_lt_iff₀ (by norm_num : (0:ℝ) < 0.51099895)]; norm_num

private lemma phi11_bounds :
    (199.0 : ℝ) < phi ^ 11 ∧ phi ^ 11 < (199.1 : ℝ) := by
  have h : phi ^ 11 = phi * 89 + 55 := by
    have hf := (Real.goldenRatio_mul_fib_succ_add_fib 10 :
      Real.goldenRatio * (Nat.fib 11 : ℝ) + Nat.fib 10 = Real.goldenRatio ^ 11)
    have h₁ : (Nat.fib 11 : ℝ) = 89 := by norm_num
    have h₂ : (Nat.fib 10 : ℝ) = 55 := by norm_num
    simpa [phi, h₁, h₂] using hf.symm
  rw [h]
  constructor <;> linarith [phi_lo, phi_hi]

private lemma phi6_bounds :
    (17.94 : ℝ) < phi ^ 6 ∧ phi ^ 6 < (17.95 : ℝ) := by
  have h : phi ^ 6 = phi * 8 + 5 := by
    have hf := (Real.goldenRatio_mul_fib_succ_add_fib 5 :
      Real.goldenRatio * (Nat.fib 6 : ℝ) + Nat.fib 5 = Real.goldenRatio ^ 6)
    have h₁ : (Nat.fib 6 : ℝ) = 8 := by norm_num
    have h₂ : (Nat.fib 5 : ℝ) = 5 := by norm_num
    simpa [phi, h₁, h₂] using hf.symm
  rw [h]
  constructor <;> linarith [phi_lo, phi_hi]

/-- The PDG mu/e ratio exceeds phi^11. -/
theorem PDG_mu_e_exceeds_phi11 :
    PDG_ratio_mu_e > phi ^ (11 : ℕ) := by
  have hpdg := PDG_ratio_mu_e_bounds
  have hphi := phi11_bounds
  linarith

/-- The shortfall of phi^11 is under 4% of the tabulated mu/e ratio. -/
theorem mu_e_ratio_residual_lt_4pct :
    PDG_ratio_mu_e - phi ^ (11 : ℕ) < 0.04 * PDG_ratio_mu_e := by
  have hpdg := PDG_ratio_mu_e_bounds
  have hphi := phi11_bounds
  nlinarith

/-- The PDG tau/mu ratio is below phi^6 (the anchor overshoots). -/
theorem PDG_tau_mu_below_phi6 :
    PDG_ratio_tau_mu < phi ^ (6 : ℕ) := by
  have hpdg := PDG_ratio_tau_mu_bounds
  have hphi := phi6_bounds
  linarith

end LeptonPDGRatioAudit

namespace BosonVerification

/-! This comparison uses the integer W and Z inputs in MeV. -/

def m_W_exp : ℝ := 80377
def m_Z_exp : ℝ := 91188

def sin2_theta_W : ℝ := (3 - phi) / 6

theorem sin2_theta_W_bounds :
    (0.2302 : ℝ) < sin2_theta_W ∧ sin2_theta_W < (0.2304 : ℝ) := by
  unfold sin2_theta_W
  constructor <;> nlinarith [phi_lo, phi_hi]

def cos2_theta_W : ℝ := 1 - sin2_theta_W

theorem cos2_theta_W_bounds :
    (0.7696 : ℝ) < cos2_theta_W ∧ cos2_theta_W < (0.7698 : ℝ) := by
  unfold cos2_theta_W
  have hs := sin2_theta_W_bounds
  constructor <;> linarith [hs.1, hs.2]

def wz_mass_ratio_sq : ℝ := (3 + phi) / 6

theorem wz_ratio_eq_cos2 :
    wz_mass_ratio_sq = cos2_theta_W := by
  unfold wz_mass_ratio_sq cos2_theta_W sin2_theta_W
  ring

theorem wz_ratio_bounds :
    (0.7696 : ℝ) < wz_mass_ratio_sq ∧ wz_mass_ratio_sq < (0.7698 : ℝ) := by
  rw [wz_ratio_eq_cos2]; exact cos2_theta_W_bounds

theorem wz_ratio_exp_comparison :
    let ratio_exp := (m_W_exp / m_Z_exp) ^ 2
    (0.7765 : ℝ) < ratio_exp ∧ ratio_exp < (0.7775 : ℝ) := by
  simp only [m_W_exp, m_Z_exp]
  constructor <;> norm_num

/-- The input ratio squared is strictly larger than the formula predicts. -/
theorem wz_ratio_shortfall : wz_mass_ratio_sq < (m_W_exp / m_Z_exp) ^ 2 := by
  exact lt_trans wz_ratio_bounds.2 (lt_trans (by norm_num : (0.7698 : ℝ) < 0.7765)
    wz_ratio_exp_comparison.1)

end BosonVerification

namespace ElectroweakMasses

/-! The separate Z mass comparison uses 91187.6 MeV as its reference.
The prefactor is 2 and the effective exponent is -5 + 55 + 1 = 51.
The factor of one million converts eV to MeV. -/

def m_Z_exp : ℝ := 91187.6
def z_pred : ℝ := 2 * phi ^ (51 : ℕ) / 1000000
def cos_theta_W_rs : ℝ := Real.sqrt BosonVerification.cos2_theta_W

private lemma phi_pow51_eq : phi ^ 51 = 20365011074 * phi + 12586269025 := by
  have h :=
    (Real.goldenRatio_mul_fib_succ_add_fib 50 :
        Real.goldenRatio * (Nat.fib 51 : ℝ) + Nat.fib 50 = phi ^ 51)
  have fib51 : (Nat.fib 51 : ℝ) = 20365011074 := by norm_num
  have fib50 : (Nat.fib 50 : ℝ) = 12586269025 := by norm_num
  simpa [phi, fib51, fib50, mul_comm, mul_left_comm, add_comm, add_left_comm, add_assoc] using h.symm

/-- The stipulated formula places the Z mass in this interval in MeV. -/
theorem z_mass_bounds :
    (91075.09 : ℝ) < z_pred ∧ z_pred < (91075.10 : ℝ) := by
  unfold z_pred
  rw [phi_pow51_eq]
  constructor <;> linarith [phi_lo, phi_hi]

theorem z_relative_error :
    |z_pred - m_Z_exp| / m_Z_exp < 0.0013 := by
  have hb := z_mass_bounds
  have hexp_pos : (0 : ℝ) < m_Z_exp := by unfold m_Z_exp; norm_num
  rw [div_lt_iff₀ hexp_pos, abs_lt]
  unfold m_Z_exp
  constructor <;> nlinarith [hb.1, hb.2]

def w_pred : ℝ := z_pred * cos_theta_W_rs

/-- The W/Z mass ratio equals cos(θ_W) by construction. -/
theorem wz_ratio_eq_cos : w_pred / z_pred = cos_theta_W_rs := by
  unfold w_pred
  have hzne : z_pred ≠ 0 := ne_of_gt (by linarith [z_mass_bounds.1])
  exact mul_div_cancel_left₀ _ hzne

end ElectroweakMasses

end

end RecognitionPhysics.Physics.MassTable
