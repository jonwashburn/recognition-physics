import Mathlib

set_option autoImplicit false

namespace RecognitionPhysics.Constants.FineStructureFourLoopAudit

noncomputable section

open Real

def pull (ledger asked err : ℝ) : ℝ := (ledger - asked) / err

theorem pull_sign_flip (ledger asked err : ℝ) :
    pull ledger asked err = -((asked - ledger) / err) := by
  unfold pull
  ring

def mW2 (g u : ℝ) : ℝ := g ^ 2 * u / 4

def mZ2 (g gp u : ℝ) : ℝ := (g ^ 2 + gp ^ 2) * u / 4

def weakShareCouplings (g gp : ℝ) : ℝ := gp ^ 2 / (g ^ 2 + gp ^ 2)

def tadpoleShift (τ u : ℝ) : ℝ := u * (1 + τ)

theorem mW2_tadpoleShift (g τ u : ℝ) : mW2 g (tadpoleShift τ u) = mW2 g u * (1 + τ) := by
  unfold mW2 tadpoleShift; ring

theorem mZ2_tadpoleShift (g gp τ u : ℝ) : mZ2 g gp (tadpoleShift τ u) = mZ2 g gp u * (1 + τ) := by
  unfold mZ2 tadpoleShift; ring

theorem share_from_running_masses (g gp u : ℝ) (hu : u ≠ 0) (hg : g ^ 2 + gp ^ 2 ≠ 0) :
    1 - mW2 g u / mZ2 g gp u = weakShareCouplings g gp := by
  unfold mW2 mZ2 weakShareCouplings
  field_simp
  ring

theorem share_tadpole_invariant (g gp τ u : ℝ) (hu : u ≠ 0) (hτ : 1 + τ ≠ 0) (hg : g ^ 2 + gp ^ 2 ≠ 0) :
    1 - mW2 g (tadpoleShift τ u) / mZ2 g gp (tadpoleShift τ u) = weakShareCouplings g gp := by
  have h : tadpoleShift τ u ≠ 0 := by unfold tadpoleShift; exact mul_ne_zero hu hτ
  exact share_from_running_masses g gp _ h hg

theorem coupling_tadpole_invariant (g τ u : ℝ) (hu : u ≠ 0) (hτ : 1 + τ ≠ 0) :
    4 * mW2 g (tadpoleShift τ u) / tadpoleShift τ u = g ^ 2 := by
  have h : tadpoleShift τ u ≠ 0 := by unfold tadpoleShift; exact mul_ne_zero hu hτ
  unfold mW2
  field_simp

theorem running_mass_moves_with_tadpole (g τ u : ℝ) :
    mW2 g (tadpoleShift τ u) - mW2 g u = τ * mW2 g u := by
  unfold mW2 tadpoleShift; ring

def splittingY (aW aZ mw mz : ℝ) : ℝ := aW / mw - mw / mz * (aZ / mw)

theorem splitting_tadpole_free (aW aZ mw mz t : ℝ) (hw : mw ≠ 0) (hz : mz ≠ 0) :
    splittingY (aW + mw * t) (aZ + mz * t) mw mz = splittingY aW aZ mw mz := by
  unfold splittingY
  field_simp
  ring

def fermiRemainder (aWpole aWzero mw E : ℝ) : ℝ := (aWpole - aWzero) / mw + E

theorem fermi_remainder_tadpole_free (aWpole aWzero mw E T : ℝ) :
    fermiRemainder (aWpole + T) (aWzero + T) mw E = fermiRemainder aWpole aWzero mw E := by
  unfold fermiRemainder
  congr 2
  ring

def poleMatchedKappa (A2 mZpole2 dr Y : ℝ) : ℝ := A2 * (1 + dr) * (1 - Y) / mZpole2

theorem pole_matched_kappa_tadpole_free (A2 mZpole2 aWpole aWzero aZ mw mz E t : ℝ)
    (hw : mw ≠ 0) (hz : mz ≠ 0) :
    poleMatchedKappa A2 mZpole2 (fermiRemainder (aWpole + mw * t) (aWzero + mw * t) mw E)
        (splittingY (aWpole + mw * t) (aZ + mz * t) mw mz)
      = poleMatchedKappa A2 mZpole2 (fermiRemainder aWpole aWzero mw E) (splittingY aWpole aZ mw mz) := by
  rw [fermi_remainder_tadpole_free, splitting_tadpole_free _ _ _ _ _ hw hz]

def FermiDriven (s κ ρ : ℝ) : Prop := s * (1 - s) * ρ = κ

def WDriven (s r ρ : ℝ) : Prop := (1 - s) * ρ = r

theorem fermiDriven_shift (s₁ s₂ κ ρ₁ ρ₂ : ℝ) (h1 : FermiDriven s₁ κ ρ₁) (h2 : FermiDriven s₂ κ ρ₂) :
    (s₁ - s₂) * (1 - s₁ - s₂) * ρ₁ = -(s₂ * (1 - s₂)) * (ρ₁ - ρ₂) := by
  unfold FermiDriven at h1 h2
  linear_combination h1 - h2

theorem wDriven_shift (s₁ s₂ r ρ₁ ρ₂ : ℝ) (h1 : WDriven s₁ r ρ₁) (h2 : WDriven s₂ r ρ₂) :
    (s₁ - s₂) * ρ₁ = (1 - s₂) * (ρ₁ - ρ₂) := by
  unfold WDriven at h1 h2
  linear_combination -h1 + h2

theorem routes_opposite_and_amplified (sF sW s₂ κ r ρ₁ ρ₂ : ℝ) (hρ : ρ₁ ≠ 0)
    (hF1 : FermiDriven sF κ ρ₁) (hF2 : FermiDriven s₂ κ ρ₂)
    (hW1 : WDriven sW r ρ₁) (hW2 : WDriven s₂ r ρ₂) :
    (sF - s₂) * (1 - sF - s₂) = -(s₂ * (sW - s₂)) := by
  have hF := fermiDriven_shift sF s₂ κ ρ₁ ρ₂ hF1 hF2
  have hW := wDriven_shift sW s₂ r ρ₁ ρ₂ hW1 hW2
  have h : ((sF - s₂) * (1 - sF - s₂) + s₂ * (sW - s₂)) * ρ₁ = 0 := by
    linear_combination hF + s₂ * hW
  rcases mul_eq_zero.mp h with h0 | h0
  · linarith
  · exact absurd h0 hρ

theorem amplification_window (s : ℝ) (h1 : 0.231 ≤ s) (h2 : s ≤ 0.232) :
    2.31 < (1 - 2 * s) / s ∧ (1 - 2 * s) / s < 2.33 := by
  have hs : (0 : ℝ) < s := by linarith
  constructor
  · rw [lt_div_iff₀ hs]; linarith
  · rw [div_lt_iff₀ hs]; linarith

theorem fermiDriven_fraction_shift (s₁ s₂ κ ρ f : ℝ) (hρ : ρ ≠ 0)
    (h1 : FermiDriven s₁ (κ * (1 + f)) ρ) (h2 : FermiDriven s₂ κ ρ) :
    (s₁ - s₂) * (1 - s₁ - s₂) = f * (s₂ * (1 - s₂)) := by
  unfold FermiDriven at h1 h2
  have h : ((s₁ - s₂) * (1 - s₁ - s₂) - f * (s₂ * (1 - s₂))) * ρ = 0 := by
    linear_combination h1 - (1 + f) * h2
  rcases mul_eq_zero.mp h with h0 | h0
  · linarith
  · exact absurd h0 hρ

theorem share_response_exact (s s' f : ℝ) (h : s' * (1 - s') * (1 - f) = s * (1 - s)) :
    (s' - s) * (1 - s - s') = f * (s' * (1 - s')) := by
  linear_combination h

def rhoHat (mw mz s : ℝ) : ℝ := mw ^ 2 / (mz ^ 2 * (1 - s))

def fermiProduct (mw s ainv : ℝ) : ℝ := mw ^ 2 * s * ainv

theorem wmass_line_fixed_splitting (mw₁ mw₂ mz s₁ s₂ : ℝ) (hz : mz ≠ 0) (h1 : 1 - s₁ ≠ 0) (h2 : 1 - s₂ ≠ 0)
    (h : rhoHat mw₁ mz s₁ = rhoHat mw₂ mz s₂) :
    mw₁ ^ 2 - mw₂ ^ 2 = -(rhoHat mw₂ mz s₂ * mz ^ 2) * (s₁ - s₂) := by
  have hz2 : mz ^ 2 ≠ 0 := pow_ne_zero 2 hz
  have e1 : mw₁ ^ 2 = rhoHat mw₁ mz s₁ * mz ^ 2 * (1 - s₁) := by unfold rhoHat; field_simp
  have e2 : mw₂ ^ 2 = rhoHat mw₂ mz s₂ * mz ^ 2 * (1 - s₂) := by unfold rhoHat; field_simp
  rw [h] at e1
  linear_combination e1 - e2

theorem wmass_line_fixed_fermi (mw₁ mw₂ s₁ s₂ ainv : ℝ) (ha : ainv ≠ 0)
    (h : fermiProduct mw₁ s₁ ainv = fermiProduct mw₂ s₂ ainv) :
    (mw₁ ^ 2 - mw₂ ^ 2) * s₁ = -(mw₂ ^ 2) * (s₁ - s₂) := by
  unfold fermiProduct at h
  have h' : mw₁ ^ 2 * s₁ = mw₂ ^ 2 * s₂ := mul_right_cancel₀ ha h
  linear_combination h'

def conv (CA : ℝ) : ℝ := CA / (48 * π ^ 2)

theorem pi_sq_window : (9.8696 : ℝ) < π ^ 2 ∧ π ^ 2 < 9.869607 := by
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  constructor <;> nlinarith

theorem pi_four_window : (97.409 : ℝ) < π ^ 4 ∧ π ^ 4 < 97.4092 := by
  obtain ⟨h1, h2⟩ := pi_sq_window
  have hp : (0 : ℝ) < π ^ 2 := by positivity
  constructor
  · nlinarith [mul_pos hp (sub_pos.mpr h1)]
  · nlinarith [mul_pos hp (sub_pos.mpr h2)]

theorem conv_windows :
    0.004221714 < conv 2 ∧ conv 2 < 0.004221718 ∧ 0.006332572 < conv 3 ∧ conv 3 < 0.006332577 := by
  obtain ⟨h1, h2⟩ := pi_sq_window
  have hpos : (0 : ℝ) < 48 * π ^ 2 := by positivity
  unfold conv
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ hpos]; nlinarith
  · rw [div_lt_iff₀ hpos]; nlinarith
  · rw [lt_div_iff₀ hpos]; nlinarith
  · rw [div_lt_iff₀ hpos]; nlinarith

theorem conv_scale (CA : ℝ) : conv CA = CA / 2 * conv 2 := by
  unfold conv; ring

theorem two_targets_cannot_both_close (x t1 t2 s : ℝ) (h : 4 * s < |t1 - t2|) :
    ¬ (|x - t1| ≤ 2 * s ∧ |x - t2| ≤ 2 * s) := by
  rintro ⟨h1, h2⟩
  rw [abs_le] at h1 h2
  have h3 : |t1 - t2| ≤ 4 * s := by
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  linarith

theorem strength_iff (x b c e lam : ℝ) (hc : 0 < c) :
    |x - (b + lam * c)| ≤ e ↔ (x - b - e) / c ≤ lam ∧ lam ≤ (x - b + e) / c := by
  rw [abs_le, div_le_iff₀ hc, le_div_iff₀ hc]
  constructor
  · rintro ⟨h1, h2⟩; constructor <;> linarith
  · rintro ⟨h1, h2⟩; constructor <;> linarith

theorem two_knobs_exist (xw xo lw lo sw so c : ℝ) (hs : so ≠ 0) (hc : c ≠ 0) :
    ∃ lam ell : ℝ, xw + sw * ell = lw + lam * c ∧ xo + so * ell = lo := by
  refine ⟨(xw + sw * ((lo - xo) / so) - lw) / c, (lo - xo) / so, ?_, ?_⟩
  · have e : (xw + sw * ((lo - xo) / so) - lw) / c * c = xw + sw * ((lo - xo) / so) - lw :=
      div_mul_cancel₀ _ hc
    linarith
  · have e : (lo - xo) / so * so = lo - xo := div_mul_cancel₀ _ hs
    linarith

theorem two_knobs_unique (xw xo lw lo sw so c lam ell lam' ell' : ℝ) (hs : so ≠ 0) (hc : c ≠ 0)
    (h1 : xw + sw * ell = lw + lam * c) (h2 : xo + so * ell = lo)
    (h1' : xw + sw * ell' = lw + lam' * c) (h2' : xo + so * ell' = lo) : lam = lam' ∧ ell = ell' := by
  have he : ell = ell' := mul_left_cancel₀ hs (by linarith)
  subst he
  exact ⟨mul_right_cancel₀ hc (by linarith), rfl⟩

theorem conversion_exact (a u : ℝ) (ha : a ≠ 0) (hu : 1 + u ≠ 0) :
    1 / a - 1 / (a * (1 + u)) = u / (a * (1 + u)) := by
  field_simp; ring

theorem second_order_expansion (a k1 k2 : ℝ) (h : 1 + (k1 * a + k2 * a ^ 2) ≠ 0) :
    (k1 * a + k2 * a ^ 2) / (1 + (k1 * a + k2 * a ^ 2))
      = k1 * a + (k2 - k1 ^ 2) * a ^ 2 - 2 * k1 * k2 * a ^ 3 - k2 ^ 2 * a ^ 4
        + (k1 * a + k2 * a ^ 2) ^ 3 / (1 + (k1 * a + k2 * a ^ 2)) := by
  have e : (k1 * a + k2 * a ^ 2) / (1 + (k1 * a + k2 * a ^ 2))
      - (k1 * a + k2 * a ^ 2) ^ 3 / (1 + (k1 * a + k2 * a ^ 2))
      = k1 * a + (k2 - k1 ^ 2) * a ^ 2 - 2 * k1 * k2 * a ^ 3 - k2 ^ 2 * a ^ 4 := by
    rw [← sub_div, div_eq_iff h]; ring
  linarith

theorem second_order_coefficient (CA : ℝ) : (11 : ℝ) / 72 * CA ^ 2 - (CA / 12) ^ 2 = 7 / 48 * CA ^ 2 := by
  ring

theorem second_order_formula (CA g2 : ℝ) :
    (7 : ℝ) / 48 * CA ^ 2 * (g2 / (4 * π)) / (4 * π ^ 3) = 7 / 768 * CA ^ 2 * g2 / π ^ 4 := by
  have hp : π ≠ 0 := Real.pi_ne_zero
  field_simp; ring

def chiSq (cww cwo coo rw ro : ℝ) : ℝ :=
  (coo * rw ^ 2 - 2 * cwo * rw * ro + cww * ro ^ 2) / (cww * coo - cwo ^ 2)

theorem chiSq_uncorrelated (a b rw ro : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    chiSq a 0 b rw ro = rw ^ 2 / a + ro ^ 2 / b := by
  unfold chiSq
  have h : a * b - 0 ^ 2 = a * b := by ring
  rw [h]; field_simp; ring

def Kd : ℝ := 1.040399
def wRec : ℝ := 14081702 / 30122553

def lawCol (K lam : ℝ) : ℝ := 4 * K + lam * conv 3
def lawWeak (K lam : ℝ) : ℝ := 8 * K * wRec + lam * conv 2
def lawOne (K : ℝ) : ℝ := 8 * K * (1 - wRec)

def tCol : ℝ := lawCol Kd 1
def tWeak : ℝ := lawWeak Kd 1
def tOne : ℝ := lawOne Kd

def sigC : ℝ := 0.005012
def sigW : ℝ := 0.000443
def sigO : ℝ := 0.000649

theorem target_windows :
    4.167928571 < tCol ∧ tCol < 4.167928578 ∧
    3.895150528 < tWeak ∧ tWeak < 3.895150533 ∧
    4.432263185 < tOne ∧ tOne < 4.432263186 := by
  obtain ⟨c1, c2, c3, c4⟩ := conv_windows
  unfold tCol tWeak tOne lawCol lawWeak lawOne Kd wRec
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem four_loop_leading_coefficients (z3 : ℝ) (h1 : 1.2020569 < z3) (h2 : z3 < 1.202057) :
    (-2472.29) < (63559 / 18) + (-44948 / 9) * z3 ∧
      (63559 / 18) + (-44948 / 9) * z3 < (-2472.28) ∧
    (-627.34) < (124660945 / 62208) + (-78803 / 36) * z3 ∧
      (124660945 / 62208) + (-78803 / 36) * z3 < (-627.33) ∧
    (-120.67) < (-143035709 / 4320000) + (-1638851 / 22500) * z3 ∧
      (-143035709 / 4320000) + (-1638851 / 22500) * z3 < (-120.66) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

def sh4c : ℝ := -0.0000004619
def sh4w : ℝ := 0.0000161678
def sh4o : ℝ := 0.0000281513

theorem four_loop_shifts_le_0044_sigma :
    |sh4c| / sigC < 0.0001 ∧
      (0.036 < sh4w / sigW ∧ sh4w / sigW < 0.037) ∧
      (0.043 < sh4o / sigO ∧ sh4o / sigO < 0.044) ∧
      |sh4c| / sigC ≤ 0.044 ∧ |sh4w| / sigW ≤ 0.044 ∧ |sh4o| / sigO ≤ 0.044 ∧
      |sh4w + sh4o - 0.0000500| < 0.0000057 ∧
      |sh4w + sh4o - 0.0000500| < 0.01 * 0.0005744 := by
  unfold sh4c sh4w sh4o sigC sigW sigO
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [abs_of_neg, abs_of_pos]

def xMR19_c : ℝ := 4.1700139
def xMR19_w : ℝ := 3.8952506
def xMR19_o : ℝ := 4.4326910

def xM22_c : ℝ := 4.1700144
def xM22_w : ℝ := 3.8955879
def xM22_o : ℝ := 4.4323671

def xDGG14_c : ℝ := 4.1700153
def xDGG14_w : ℝ := 3.8961358
def xDGG14_o : ℝ := 4.4318186

def zSMDR2025_3l_c : ℝ := -0.39664611
def zSMDR2025_3l_w : ℝ := -0.77239657
def zSMDR2025_3l_o : ℝ := -0.30566108

def zSMDR2025_4l_c : ℝ := zSMDR2025_3l_c - sh4c / sigC
def zSMDR2025_4l_w : ℝ := zSMDR2025_3l_w - sh4w / sigW
def zSMDR2025_4l_o : ℝ := zSMDR2025_3l_o - sh4o / sigO

def AllThreeWithinOne (zc zw zo : ℝ) : Prop := |zc| < 1 ∧ |zw| < 1 ∧ |zo| < 1

theorem four_loop_table_pulls_v20 :
    ((-0.425 < pull tCol (xMR19_c + sh4c) sigC ∧ pull tCol (xMR19_c + sh4c) sigC < -0.415) ∧
     (-0.265 < pull tWeak (xMR19_w + sh4w) sigW ∧ pull tWeak (xMR19_w + sh4w) sigW < -0.255) ∧
     (-0.705 < pull tOne (xMR19_o + sh4o) sigO ∧ pull tOne (xMR19_o + sh4o) sigO < -0.695)) ∧
    ((-0.425 < pull tCol (xM22_c + sh4c) sigC ∧ pull tCol (xM22_c + sh4c) sigC < -0.415) ∧
     (-1.025 < pull tWeak (xM22_w + sh4w) sigW ∧ pull tWeak (xM22_w + sh4w) sigW < -1.015) ∧
     (-0.205 < pull tOne (xM22_o + sh4o) sigO ∧ pull tOne (xM22_o + sh4o) sigO < -0.195)) ∧
    ((-0.405 < zSMDR2025_4l_c ∧ zSMDR2025_4l_c < -0.395) ∧
     (-0.815 < zSMDR2025_4l_w ∧ zSMDR2025_4l_w < -0.805) ∧
     (-0.355 < zSMDR2025_4l_o ∧ zSMDR2025_4l_o < -0.345)) ∧
    ((-0.425 < pull tCol (xDGG14_c + sh4c) sigC ∧ pull tCol (xDGG14_c + sh4c) sigC < -0.415) ∧
     (-2.265 < pull tWeak (xDGG14_w + sh4w) sigW ∧ pull tWeak (xDGG14_w + sh4w) sigW < -2.255) ∧
     (0.635 < pull tOne (xDGG14_o + sh4o) sigO ∧ pull tOne (xDGG14_o + sh4o) sigO < 0.645)) := by
  obtain ⟨tc1, tc2, tw1, tw2, to1, to2⟩ := target_windows
  have hpc : (0 : ℝ) < sigC := by unfold sigC; norm_num
  have hpw : (0 : ℝ) < sigW := by unfold sigW; norm_num
  have hpo : (0 : ℝ) < sigO := by unfold sigO; norm_num
  have hlo : ∀ a b e c : ℝ, 0 < e → c * e < a - b → c < pull a b e :=
    fun _ _ _ _ he h => (lt_div_iff₀ he).2 h
  have hhi : ∀ a b e c : ℝ, 0 < e → a - b < c * e → pull a b e < c :=
    fun _ _ _ _ he h => (div_lt_iff₀ he).2 h
  refine ⟨⟨⟨hlo _ _ _ _ hpc ?_, hhi _ _ _ _ hpc ?_⟩,
           ⟨hlo _ _ _ _ hpw ?_, hhi _ _ _ _ hpw ?_⟩,
           ⟨hlo _ _ _ _ hpo ?_, hhi _ _ _ _ hpo ?_⟩⟩,
          ⟨⟨hlo _ _ _ _ hpc ?_, hhi _ _ _ _ hpc ?_⟩,
           ⟨hlo _ _ _ _ hpw ?_, hhi _ _ _ _ hpw ?_⟩,
           ⟨hlo _ _ _ _ hpo ?_, hhi _ _ _ _ hpo ?_⟩⟩,
          ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩,
          ⟨⟨hlo _ _ _ _ hpc ?_, hhi _ _ _ _ hpc ?_⟩,
           ⟨hlo _ _ _ _ hpw ?_, hhi _ _ _ _ hpw ?_⟩,
           ⟨hlo _ _ _ _ hpo ?_, hhi _ _ _ _ hpo ?_⟩⟩⟩
  all_goals
    dsimp only [zSMDR2025_4l_c, zSMDR2025_4l_w, zSMDR2025_4l_o,
      zSMDR2025_3l_c, zSMDR2025_3l_w, zSMDR2025_3l_o,
      xMR19_c, xMR19_w, xMR19_o, xM22_c, xM22_w, xM22_o, xDGG14_c, xDGG14_w, xDGG14_o,
      sh4c, sh4w, sh4o, sigC, sigW, sigO]
    first | norm_num; done | linarith

theorem four_loop_closure_verdicts :
    AllThreeWithinOne (pull tCol (xMR19_c + sh4c) sigC) (pull tWeak (xMR19_w + sh4w) sigW)
      (pull tOne (xMR19_o + sh4o) sigO) ∧
    AllThreeWithinOne zSMDR2025_4l_c zSMDR2025_4l_w zSMDR2025_4l_o ∧
    ¬ AllThreeWithinOne (pull tCol (xM22_c + sh4c) sigC) (pull tWeak (xM22_w + sh4w) sigW)
      (pull tOne (xM22_o + sh4o) sigO) ∧
    pull tWeak (xDGG14_w + sh4w) sigW < -2 := by
  obtain ⟨⟨⟨c1, c2⟩, ⟨w1, w2⟩, ⟨o1, o2⟩⟩, ⟨_, ⟨mw1, mw2⟩, _⟩,
    ⟨⟨sc1, sc2⟩, ⟨sw1, sw2⟩, ⟨so1, so2⟩⟩, ⟨_, ⟨dw1, dw2⟩, _⟩⟩ := four_loop_table_pulls_v20
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, by linarith⟩
  · rw [abs_lt]; constructor <;> linarith
  · rw [abs_lt]; constructor <;> linarith
  · rw [abs_lt]; constructor <;> linarith
  · rw [abs_lt]; constructor <;> linarith
  · rw [abs_lt]; constructor <;> linarith
  · rw [abs_lt]; constructor <;> linarith
  · intro h
    have hw := (abs_lt.mp h.2.1).1
    linarith

def band3l_QV91_w : ℝ := -0.88246242
def band3l_QV91_o : ℝ := -0.23497908
def band3l_QV250_w : ℝ := -0.80197367
def band3l_QV250_o : ℝ := -0.28310548
def band3l_QGF91_w : ℝ := -0.75920812
def band3l_QGF91_o : ℝ := -0.31458299
def band3l_QGF250_w : ℝ := -0.78484062
def band3l_QGF250_o : ℝ := -0.29724274

theorem smdr2025_scale_band_after_four_loops :
    AllThreeWithinOne zSMDR2025_4l_c (band3l_QV91_w - sh4w / sigW) (band3l_QV91_o - sh4o / sigO) ∧
    AllThreeWithinOne zSMDR2025_4l_c (band3l_QV250_w - sh4w / sigW) (band3l_QV250_o - sh4o / sigO) ∧
    AllThreeWithinOne zSMDR2025_4l_c (band3l_QGF91_w - sh4w / sigW) (band3l_QGF91_o - sh4o / sigO) ∧
    AllThreeWithinOne zSMDR2025_4l_c (band3l_QGF250_w - sh4w / sigW) (band3l_QGF250_o - sh4o / sigO) ∧
    (-0.925 < band3l_QV91_w - sh4w / sigW ∧ band3l_QGF91_w - sh4w / sigW < -0.795) ∧
    (-0.365 < band3l_QGF91_o - sh4o / sigO ∧ band3l_QV91_o - sh4o / sigO < -0.275) := by
  unfold AllThreeWithinOne zSMDR2025_4l_c zSMDR2025_3l_c
    band3l_QV91_w band3l_QV91_o band3l_QV250_w band3l_QV250_o
    band3l_QGF91_w band3l_QGF91_o band3l_QGF250_w band3l_QGF250_o
    sh4c sh4w sh4o sigC sigW sigO
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    (try rw [abs_lt]; try constructor) <;> norm_num

def mZ_PDG24 : ℝ := 91.1876
def sSMDR : ℝ := 0.2315237
def mwSMDR : ℝ := 80.35022
def ainvSMDR : ℝ := 128.08744

def sHybrid : ℝ := 0.2315868
def mwHybrid : ℝ := 80.34663
def ainvHybrid : ℝ := 128.08750

def sSwap : ℝ := 0.2315848
def mwSwap : ℝ := 80.34698
def ainvSwap : ℝ := 128.08748

def mwOnShell : ℝ := 80.35122

theorem fermi_swap_explains_97_percent :
    0.968 < (sSwap - sSMDR) / (sHybrid - sSMDR) ∧
      (sSwap - sSMDR) / (sHybrid - sSMDR) < 0.969 ∧
      |sSwap - sHybrid| ≤ 0.0000021 := by
  unfold sSwap sSMDR sHybrid
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [abs_le]; constructor <;> norm_num

theorem split_sits_in_fermi_relation :
    |rhoHat mwHybrid mZ_PDG24 sHybrid / rhoHat mwSMDR mZ_PDG24 sSMDR - 1| < 0.00001 ∧
      1.00018 < fermiProduct mwHybrid sHybrid ainvHybrid / fermiProduct mwSMDR sSMDR ainvSMDR ∧
      fermiProduct mwHybrid sHybrid ainvHybrid / fermiProduct mwSMDR sSMDR ainvSMDR < 1.00019 := by
  unfold rhoHat fermiProduct mwHybrid mwSMDR mZ_PDG24 sHybrid sSMDR ainvHybrid ainvSMDR
  refine ⟨?_, by norm_num, by norm_num⟩
  rw [abs_lt]; constructor <;> norm_num

theorem swap_moves_only_the_fermi_remainder :
    |rhoHat mwSwap mZ_PDG24 sSwap / rhoHat mwSMDR mZ_PDG24 sSMDR - 1| < 0.000002 ∧
      1.00018 < fermiProduct mwSwap sSwap ainvSwap / fermiProduct mwSMDR sSMDR ainvSMDR ∧
      fermiProduct mwSwap sSwap ainvSwap / fermiProduct mwSMDR sSMDR ainvSMDR < 1.00019 := by
  unfold rhoHat fermiProduct mwSwap mwSMDR mZ_PDG24 sSwap sSMDR ainvSwap ainvSMDR
  refine ⟨?_, by norm_num, by norm_num⟩
  rw [abs_lt]; constructor <;> norm_num

theorem order_ladder_contracts :
    let s22 : ℝ := 0.2315008
    let s252 : ℝ := 0.2315333
    let s2525 : ℝ := 0.2315196
    |s2525 - s252| < |s252 - s22| ∧ |sSMDR - s2525| < |s2525 - s252| := by
  unfold sSMDR
  constructor <;> norm_num [abs_of_pos, abs_of_neg]

theorem three_organisations_MW_and_measured :
    mwHybrid < mwSMDR ∧ mwSMDR < mwOnShell ∧
      mwOnShell - mwSMDR ≤ 0.00101 ∧ 0.0035 < mwSMDR - mwHybrid ∧
      (1.3 * 0.0133 < 80.3692 - mwHybrid ∧ 80.3692 - mwHybrid < 1.8 * 0.0133) ∧
      (1.3 * 0.0133 < 80.3692 - mwSMDR ∧ 80.3692 - mwSMDR < 1.8 * 0.0133) ∧
      (1.3 * 0.0133 < 80.3692 - mwOnShell ∧ 80.3692 - mwOnShell < 1.8 * 0.0133) := by
  unfold mwHybrid mwSMDR mwOnShell
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩

def smdrWeakRes3l : ℝ := zSMDR2025_3l_w * sigW
def smdrWeakRes4l : ℝ := smdrWeakRes3l - sh4w
def smdrWeakInputErr : ℝ := 0.000114
def smdrWeakScaleBandErr : ℝ := 0.000050
def hybridPureWeakSpread : ℝ := 0.000643

theorem smdr2025_weak_input_only_caveat :
    (-0.000343 < smdrWeakRes3l ∧ smdrWeakRes3l < -0.000341) ∧
    (-0.000359 < smdrWeakRes4l ∧ smdrWeakRes4l < -0.000357) ∧
    (-3.01 < smdrWeakRes3l / smdrWeakInputErr ∧ smdrWeakRes3l / smdrWeakInputErr < -2.99) ∧
    (-3.15 < smdrWeakRes4l / smdrWeakInputErr ∧ smdrWeakRes4l / smdrWeakInputErr < -3.13) ∧
    (2.74 ^ 2 * (smdrWeakInputErr ^ 2 + smdrWeakScaleBandErr ^ 2) < smdrWeakRes3l ^ 2 ∧
     smdrWeakRes3l ^ 2 < 2.76 ^ 2 * (smdrWeakInputErr ^ 2 + smdrWeakScaleBandErr ^ 2)) ∧
    (2.87 ^ 2 * (smdrWeakInputErr ^ 2 + smdrWeakScaleBandErr ^ 2) < smdrWeakRes4l ^ 2 ∧
     smdrWeakRes4l ^ 2 < 2.89 ^ 2 * (smdrWeakInputErr ^ 2 + smdrWeakScaleBandErr ^ 2)) ∧
    (0.00064 < hybridPureWeakSpread ∧ hybridPureWeakSpread < 0.00065) := by
  unfold smdrWeakRes4l smdrWeakRes3l zSMDR2025_3l_w sigW sh4w
    smdrWeakInputErr smdrWeakScaleBandErr hybridPureWeakSpread
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> norm_num

theorem plain_msbar_weak_pull_and_exclusivity :
    (pull (lawWeak Kd 0) xMR19_w sigW < -9.75 ∧ -9.76 < pull (lawWeak Kd 0) xMR19_w sigW) ∧
    (∀ x : ℝ, ¬ (|x - lawWeak Kd 0| ≤ 2 * sigW ∧ |x - lawWeak Kd 1| ≤ 2 * sigW)) := by
  refine ⟨?_, ?_⟩
  · unfold pull lawWeak Kd wRec xMR19_w sigW
    constructor <;> norm_num
  · intro x
    apply two_targets_cannot_both_close
    obtain ⟨c1, _, _, _⟩ := conv_windows
    have e : lawWeak Kd 0 - lawWeak Kd 1 = -conv 2 := by unfold lawWeak; ring
    rw [e, abs_neg, abs_of_pos (by linarith)]
    unfold sigW; linarith

theorem conversion_strength_selects_one (n : ℤ) (h : |xMR19_w - lawWeak Kd (n : ℝ)| ≤ 2 * sigW) : n = 1 := by
  obtain ⟨c1, c2, _, _⟩ := conv_windows
  rw [abs_le] at h
  unfold lawWeak Kd wRec xMR19_w sigW at h
  have hcpos : (0 : ℝ) ≤ conv 2 := by linarith
  have hlo : (0.81 : ℝ) < (n : ℝ) := by
    by_contra hc; push_neg at hc
    nlinarith [mul_nonneg (sub_nonneg.mpr hc) hcpos, mul_pos (by norm_num : (0 : ℝ) < 0.81) (sub_pos.mpr c2)]
  have hhi : (n : ℝ) < 1.24 := by
    by_contra hc; push_neg at hc
    nlinarith [mul_nonneg (sub_nonneg.mpr hc) hcpos, mul_pos (by norm_num : (0 : ℝ) < 1.24) (sub_pos.mpr c1)]
  have h5 : (0 : ℤ) < n := by exact_mod_cast (by linarith : (0 : ℝ) < (n : ℝ))
  have h6 : n < 2 := by exact_mod_cast (by linarith : (n : ℝ) < 2)
  omega

def secondOrderWeak : ℝ := 28 / (768 * xMR19_w * π ^ 4)

theorem second_order_conversion_evanescent_band (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    0.11 * sigW < secondOrderWeak * (1 - 27 / 56 * t) ∧
      secondOrderWeak * (1 - 27 / 56 * t) < 0.22 * sigW := by
  obtain ⟨p1, p2⟩ := pi_four_window
  have hpos : (0 : ℝ) < 768 * xMR19_w * π ^ 4 := by unfold xMR19_w; positivity
  have hw1 : (0.0000960 : ℝ) < secondOrderWeak := by
    unfold secondOrderWeak; rw [lt_div_iff₀ hpos]; unfold xMR19_w; nlinarith
  have hw2 : secondOrderWeak < 0.0000961 := by
    unfold secondOrderWeak; rw [div_lt_iff₀ hpos]; unfold xMR19_w; nlinarith
  have hwnn : (0 : ℝ) ≤ secondOrderWeak := by linarith
  unfold sigW
  constructor
  · nlinarith [mul_nonneg h0 hwnn, mul_nonneg (sub_nonneg.mpr h1) hwnn]
  · nlinarith [mul_nonneg h0 hwnn, mul_nonneg (sub_nonneg.mpr h1) hwnn]

def hRef24 : ℝ := 0.02783

def slopeW_had : ℝ := -1.095498
def slopeO_had : ℝ := 11.983362

def rMR19_w0 : ℝ := -0.000100048
def rMR19_o0 : ℝ := -0.000427787
def rSMDR_w0 : ℝ := zSMDR2025_3l_w * sigW
def rSMDR_o0 : ℝ := zSMDR2025_3l_o * sigO

def resW_MR19 (h : ℝ) : ℝ := rMR19_w0 + slopeW_had * (h - hRef24)
def resO_MR19 (h : ℝ) : ℝ := rMR19_o0 + slopeO_had * (h - hRef24)
def resW_SMDR (h : ℝ) : ℝ := rSMDR_w0 + slopeW_had * (h - hRef24)
def resO_SMDR (h : ℝ) : ℝ := rSMDR_o0 + slopeO_had * (h - hRef24)

def restO : ℝ := 0.0002022203
def thS : ℝ := 0.0004077148
def sigOwnSqO (sd : ℝ) : ℝ := restO ^ 2 + (slopeO_had * sd) ^ 2 + thS ^ 2

theorem hadronic_windows_MR19_and_SMDR2025 :
    (∀ h : ℝ, 0.027812 ≤ h → h ≤ 0.027919 → |resW_MR19 h| < sigW ∧ |resO_MR19 h| < sigO) ∧
    (∀ h : ℝ, 0.027758 ≤ h → h ≤ 0.027974 → |resW_MR19 h| ≤ 2 * sigW ∧ |resO_MR19 h| ≤ 2 * sigO) ∧
    (∀ h : ℝ, 0.027793 ≤ h → h ≤ 0.027900 → |resW_SMDR h| < sigW ∧ |resO_SMDR h| < sigO) ∧
    (∀ h : ℝ, 0.027739 ≤ h → h ≤ 0.027954 → |resW_SMDR h| ≤ 2 * sigW ∧ |resO_SMDR h| ≤ 2 * sigO) ∧
    (∀ h : ℝ, resO_MR19 h = 0 → 0.027865 < h ∧ h < 0.027866) ∧
    (∀ h : ℝ, resO_SMDR h = 0 → 0.027846 < h ∧ h < 0.027847) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h h1 h2
    unfold resW_MR19 resO_MR19 rMR19_w0 rMR19_o0 slopeW_had slopeO_had hRef24 sigW sigO
    constructor <;> rw [abs_lt] <;> constructor <;> linarith
  · intro h h1 h2
    unfold resW_MR19 resO_MR19 rMR19_w0 rMR19_o0 slopeW_had slopeO_had hRef24 sigW sigO
    constructor <;> rw [abs_le] <;> constructor <;> linarith
  · intro h h1 h2
    unfold resW_SMDR resO_SMDR rSMDR_w0 rSMDR_o0 zSMDR2025_3l_w zSMDR2025_3l_o
      slopeW_had slopeO_had hRef24 sigW sigO
    constructor <;> rw [abs_lt] <;> constructor <;> linarith
  · intro h h1 h2
    unfold resW_SMDR resO_SMDR rSMDR_w0 rSMDR_o0 zSMDR2025_3l_w zSMDR2025_3l_o
      slopeW_had slopeO_had hRef24 sigW sigO
    constructor <;> rw [abs_le] <;> constructor <;> linarith
  · intro h he
    unfold resO_MR19 rMR19_o0 slopeO_had hRef24 at he
    constructor <;> linarith
  · intro h he
    unfold resO_SMDR rSMDR_o0 zSMDR2025_3l_o sigO slopeO_had hRef24 at he
    constructor <;> linarith

theorem dispersive_ee_strained_outside_two_errors :

    (resO_MR19 0.02761 < 0 ∧ 4 * sigOwnSqO 0.00011 < resO_MR19 0.02761 ^ 2) ∧
    (resO_MR19 0.02760 < 0 ∧ 4 * sigOwnSqO 0.00010 < resO_MR19 0.02760 ^ 2) ∧
    (resO_MR19 0.02755 < 0 ∧ 4 * sigOwnSqO 0.00013 < resO_MR19 0.02755 ^ 2) ∧
    (resO_MR19 0.02761 < 0 ∧ 4 * sigOwnSqO 0.00010 < resO_MR19 0.02761 ^ 2) ∧

    (resO_SMDR 0.02761 < 0 ∧ 4 * sigOwnSqO 0.00011 < resO_SMDR 0.02761 ^ 2) ∧
    (resO_SMDR 0.02760 < 0 ∧ 4 * sigOwnSqO 0.00010 < resO_SMDR 0.02760 ^ 2) ∧
    (resO_SMDR 0.02755 < 0 ∧ 4 * sigOwnSqO 0.00013 < resO_SMDR 0.02755 ^ 2) ∧
    (resO_SMDR 0.02761 < 0 ∧ 4 * sigOwnSqO 0.00010 < resO_SMDR 0.02761 ^ 2) ∧

    (resO_MR19 0.02761 / sigO < -4.7 ∧ resO_MR19 0.02760 / sigO < -4.9 ∧
     resO_MR19 0.02755 / sigO < -5.8) ∧
    (resO_SMDR 0.02761 / sigO < -4.36 ∧ resO_SMDR 0.02760 / sigO < -4.54 ∧
     resO_SMDR 0.02755 / sigO < -5.47) := by
  unfold resO_MR19 resO_SMDR rMR19_o0 rSMDR_o0 zSMDR2025_3l_o sigOwnSqO
    slopeO_had hRef24 restO thS sigO
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩,
    ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩,
    ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;> norm_num

def ThirdOrderFermiRemainderOpen (f : ℝ) : Prop := |f| ≤ 0.00002

def TrueWeakShareInOneErrorWindowOpen (s : ℝ) : Prop := 0.23148 ≤ s ∧ s ≤ 0.231533

def HadronicInputInClosingWindowOpen (h : ℝ) : Prop := 0.027739 ≤ h ∧ h ≤ 0.027954

def FourDirectionStrengthOneOpen (lam : ℝ) : Prop := lam = 1

def SecondOrderEvanescentCouplingOpen (t : ℝ) : Prop := 0 ≤ t ∧ t ≤ 1

def LedgerLowEndMatchingOpen (wConstant : ℝ) : Prop := wConstant / (16 * π ^ 2) = conv 2

theorem ledgerLowEndMatching_first_order : LedgerLowEndMatchingOpen (2 / 3) := by
  unfold LedgerLowEndMatchingOpen conv
  have hpi : π ≠ 0 := Real.pi_ne_zero
  field_simp; ring

theorem smdr_rows_close_of_hadronic_in_window (h : ℝ) (hh : HadronicInputInClosingWindowOpen h) :
    |resW_SMDR h| ≤ 2 * sigW ∧ |resO_SMDR h| ≤ 2 * sigO :=
  hadronic_windows_MR19_and_SMDR2025.2.2.2.1 h hh.1 hh.2

end

end RecognitionPhysics.Constants.FineStructureFourLoopAudit
