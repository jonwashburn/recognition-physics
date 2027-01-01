import Mathlib
import RecognitionPhysics.Derivation.Constants
import RecognitionPhysics.Derivation.Constants.KDisplayCore
import RecognitionPhysics.Derivation.Constants.Alpha

namespace RecognitionPhysics.Derivation
namespace Constants
namespace RSNativeUnits

abbrev Time := ℝ
abbrev Length := ℝ
abbrev Velocity := ℝ
abbrev Energy := ℝ
abbrev Action := ℝ
abbrev Mass := ℝ
abbrev Frequency := ℝ
abbrev Momentum := ℝ
abbrev Charge := ℝ

@[simp] def tick : Time := Constants.tick

@[simp] def voxel : Length := 1

@[simp] def c : Velocity := 1

@[simp] noncomputable def U : RSUnits :=
{ tau0 := tick
, ell0 := voxel
, c := c
, c_ell0_tau0 := by simp [tick, voxel, c] }

@[simp] lemma U_tau0 : U.tau0 = 1 := rfl
@[simp] lemma U_ell0 : U.ell0 = 1 := rfl
@[simp] lemma U_c : U.c = 1 := rfl

@[simp] noncomputable def cohQuantum : ℝ := E_coh

@[simp] noncomputable def energy_raw (E : Energy) : ℝ := E * cohQuantum

@[simp] noncomputable def hbarQuantum : ℝ := cohQuantum * tick

@[simp] noncomputable def action_raw (A : Action) : ℝ := A * hbarQuantum

@[simp] lemma hbarQuantum_eq_Ecoh : hbarQuantum = E_coh := by
  simp [hbarQuantum, cohQuantum, tick]

@[simp] noncomputable def massQuantum : ℝ := cohQuantum

@[simp] noncomputable def mass_raw (m : Mass) : ℝ := m * massQuantum

@[simp] noncomputable def freqQuantum : Frequency := 1 / tick

@[simp] noncomputable def freq_raw (f : Frequency) : ℝ := f * freqQuantum

@[simp] noncomputable def momentumQuantum : ℝ := cohQuantum / c

@[simp] noncomputable def momentum_raw (p : Momentum) : ℝ := p * momentumQuantum

@[simp] lemma momentumQuantum_eq_cohQuantum : momentumQuantum = cohQuantum := by
  simp [momentumQuantum, c]

@[simp] noncomputable def phiRung (n : ℤ) : ℝ := phi ^ n

@[simp] noncomputable def scaleByPhi (x : ℝ) (n : ℤ) : ℝ := x * phiRung n

lemma phiRung_pos (n : ℤ) : 0 < phiRung n := by
  simp [phiRung]
  exact zpow_pos phi_pos n

lemma phiRung_zero : phiRung 0 = 1 := by simp [phiRung]

lemma phiRung_one : phiRung 1 = phi := by simp [phiRung]

lemma phiRung_neg_one : phiRung (-1) = 1 / phi := by
  simp only [phiRung, zpow_neg_one, one_div]

lemma phiRung_add (m n : ℤ) : phiRung (m + n) = phiRung m * phiRung n := by
  simp only [phiRung]
  exact zpow_add₀ phi_ne_zero m n

lemma phiRung_neg (n : ℤ) : phiRung (-n) = 1 / phiRung n := by
  simp only [phiRung, one_div]
  rw [zpow_neg]

@[simp] def octavePeriod : Time := 8 * tick

@[simp] def breathCycle : Time := 1024 * tick

def ticksToOctaves (t : ℕ) : ℕ := t / 8

def octavePhase (t : ℕ) : Fin 8 := ⟨t % 8, Nat.mod_lt t (by norm_num)⟩

@[simp] noncomputable def gap45 : ℝ := phiRung 45

@[simp] def syncPeriod : ℕ := 360

lemma syncPeriod_eq_lcm : syncPeriod = Nat.lcm 8 45 := by decide

@[simp] noncomputable def tau_rec : Time :=
  Constants.RSUnits.tau_rec_display U

@[simp] noncomputable def lambda_kin : Length :=
  Constants.RSUnits.lambda_kin_display U

theorem tau_rec_eq_K_gate_ratio :
    tau_rec = Constants.RSUnits.K_gate_ratio := by
  unfold tau_rec
  have hlog : Real.log phi ≠ 0 := ne_of_gt (Real.log_pos one_lt_phi)
  simp [Constants.RSUnits.tau_rec_display, Constants.RSUnits.K_gate_ratio, U, tick]
  field_simp [hlog]
  ring

theorem lambda_kin_eq_K_gate_ratio :
    lambda_kin = Constants.RSUnits.K_gate_ratio := by
  unfold lambda_kin
  have hlog : Real.log phi ≠ 0 := ne_of_gt (Real.log_pos one_lt_phi)
  simp [Constants.RSUnits.lambda_kin_display, Constants.RSUnits.K_gate_ratio, U, voxel]
  field_simp [hlog]
  ring

noncomputable def planckTime_rs : Time :=

  tick * Real.sqrt (Constants.G / (c ^ 3))

noncomputable def planckLength_rs : Length :=
  c * planckTime_rs

noncomputable def planckMass_rs : Mass :=
  Real.sqrt (hbarQuantum * c / Constants.G)

noncomputable def planckEnergy_rs : Energy := planckMass_rs

noncomputable def alphaInv_rs : ℝ := Constants.alphaInv

noncomputable def K_rs : ℝ := Constants.RSUnits.K_gate_ratio

noncomputable def E_coh_rs : ℝ := phiRung (-5)

lemma E_coh_rs_eq_E_coh : E_coh_rs = E_coh := by
  simp only [E_coh_rs, phiRung, E_coh, cLagLock]

  have h : phi ^ (-5 : ℤ) = phi ^ ((-5 : ℤ) : ℝ) := by
    rw [← Real.rpow_intCast phi (-5)]
  rw [h]
  congr 1
  norm_cast

structure ExternalCalibration where

  seconds_per_tick : ℝ

  meters_per_voxel : ℝ

  joules_per_coh : ℝ

  seconds_pos : 0 < seconds_per_tick
  meters_pos : 0 < meters_per_voxel
  joules_pos : 0 < joules_per_coh

  speed_consistent : meters_per_voxel / seconds_per_tick = 299792458

@[simp] noncomputable def to_seconds (cal : ExternalCalibration) (t : Time) : ℝ :=
  t * cal.seconds_per_tick

@[simp] noncomputable def to_meters (cal : ExternalCalibration) (L : Length) : ℝ :=
  L * cal.meters_per_voxel

@[simp] noncomputable def to_m_per_s (cal : ExternalCalibration) (v : Velocity) : ℝ :=
  v * (cal.meters_per_voxel / cal.seconds_per_tick)

@[simp] noncomputable def to_joules (cal : ExternalCalibration) (E : Energy) : ℝ :=
  E * cal.joules_per_coh

@[simp] noncomputable def to_kg (cal : ExternalCalibration) (m : Mass) : ℝ :=
  m * cal.joules_per_coh / (299792458 ^ 2)

@[simp] noncomputable def to_hertz (cal : ExternalCalibration) (f : Frequency) : ℝ :=
  f / cal.seconds_per_tick

theorem c_in_si (cal : ExternalCalibration) :
    to_m_per_s cal c = 299792458 := by
  simp [to_m_per_s, c, cal.speed_consistent]

end RSNativeUnits
end Constants
end RecognitionPhysics.Derivation
