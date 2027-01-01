import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

noncomputable section

namespace RecognitionPhysics.Quantum.RecognitionFirst.NativeMassShellClock

def energy (E c p : ℝ) : ℝ := Real.sqrt (E ^ 2 + c ^ 2 * p ^ 2)

def clockGap (Eg Ee c p : ℝ) : ℝ := energy Ee c p - energy Eg c p

def clockRatio (Eg Ee c p : ℝ) : ℝ := clockGap Eg Ee c p / (Ee - Eg)

lemma radicand_nonneg (E c p : ℝ) : 0 ≤ E ^ 2 + c ^ 2 * p ^ 2 := by positivity

lemma energy_nonneg (E c p : ℝ) : 0 ≤ energy E c p := Real.sqrt_nonneg _

lemma energy_sq (E c p : ℝ) : energy E c p ^ 2 = E ^ 2 + c ^ 2 * p ^ 2 :=
  Real.sq_sqrt (radicand_nonneg E c p)

lemma energy_pos {E : ℝ} (hE : 0 < E) (c p : ℝ) : 0 < energy E c p := by
  apply Real.sqrt_pos.2
  nlinarith [sq_pos_of_pos hE, mul_nonneg (sq_nonneg c) (sq_nonneg p)]

lemma rest_energy {E : ℝ} (hE : 0 ≤ E) (c : ℝ) : energy E c 0 = E := by
  simp [energy, Real.sqrt_sq hE]

lemma energy_ge {E : ℝ} (hE : 0 ≤ E) (c p : ℝ) : E ≤ energy E c p := by
  have hs := energy_sq E c p
  have hn := energy_nonneg E c p
  nlinarith [mul_nonneg (sq_nonneg c) (sq_nonneg p)]

lemma energy_gt {E c p : ℝ} (hE : 0 ≤ E) (hc : 0 < c) (hp : p ≠ 0) :
    E < energy E c p := by
  have hs := energy_sq E c p
  have hn := energy_nonneg E c p
  have hcp : 0 < c ^ 2 * p ^ 2 := mul_pos (sq_pos_of_pos hc) (sq_pos_of_ne_zero hp)
  nlinarith

lemma energy_strictMono {Eg Ee : ℝ} (hg : 0 ≤ Eg) (hge : Eg < Ee) (c p : ℝ) :
    energy Eg c p < energy Ee c p := by
  have hsg := energy_sq Eg c p
  have hse := energy_sq Ee c p
  have hng := energy_nonneg Eg c p
  have hne := energy_nonneg Ee c p
  nlinarith

theorem clockGap_rest {Eg Ee : ℝ} (hg : 0 ≤ Eg) (he : 0 ≤ Ee) (c : ℝ) :
    clockGap Eg Ee c 0 = Ee - Eg := by
  simp [clockGap, rest_energy hg, rest_energy he]

theorem clockGap_rationalized {Eg Ee : ℝ} (hg : 0 < Eg) (he : 0 < Ee) (c p : ℝ) :
    clockGap Eg Ee c p = (Ee - Eg) * (Ee + Eg) /
      (energy Ee c p + energy Eg c p) := by
  have hd : energy Ee c p + energy Eg c p ≠ 0 :=
    ne_of_gt (add_pos (energy_pos he c p) (energy_pos hg c p))
  apply (eq_div_iff hd).2
  dsimp [clockGap]
  nlinarith [energy_sq Ee c p, energy_sq Eg c p]

theorem clockRatio_eq {Eg Ee : ℝ} (hg : 0 < Eg) (hge : Eg < Ee) (c p : ℝ) :
    clockRatio Eg Ee c p = (Ee + Eg) / (energy Ee c p + energy Eg c p) := by
  have he : 0 < Ee := lt_trans hg hge
  have hgap : Ee - Eg ≠ 0 := sub_ne_zero.mpr (ne_of_gt hge)
  unfold clockRatio
  rw [clockGap_rationalized hg he]
  field_simp

theorem clockRatio_strict_slowing {Eg Ee c p : ℝ} (hg : 0 < Eg)
    (hge : Eg < Ee) (hc : 0 < c) (hp : p ≠ 0) :
    0 < clockRatio Eg Ee c p ∧ clockRatio Eg Ee c p < 1 := by
  have he : 0 < Ee := lt_trans hg hge
  have hd : 0 < energy Ee c p + energy Eg c p :=
    add_pos (energy_pos he c p) (energy_pos hg c p)
  rw [clockRatio_eq hg hge]
  constructor
  · exact div_pos (add_pos he hg) hd
  · apply (div_lt_one hd).2
    exact add_lt_add (energy_gt (le_of_lt he) hc hp) (energy_gt (le_of_lt hg) hc hp)

theorem clockRatio_rest {Eg Ee : ℝ} (hg : 0 < Eg) (hge : Eg < Ee) (c : ℝ) :
    clockRatio Eg Ee c 0 = 1 := by
  rw [clockRatio_eq hg hge, rest_energy (le_of_lt hg),
    rest_energy (le_of_lt (lt_trans hg hge))]
  exact div_self (ne_of_gt (by linarith))

def latticeEnergy (E c q : ℝ) : ℝ := energy E c (Real.sin q)

def latticeVelocity (E c q : ℝ) : ℝ :=
  Real.cos q * c ^ 2 * Real.sin q / latticeEnergy E c q

def coreVelocity (E c p : ℝ) : ℝ := c ^ 2 * p / energy E c p

theorem latticeVelocity_correction (E c q : ℝ) :
    latticeVelocity E c q = Real.cos q * coreVelocity E c (Real.sin q) := by
  simp only [latticeVelocity, coreVelocity, latticeEnergy]
  ring

theorem latticeEnergy_mul_velocity {E : ℝ} (hE : 0 < E) (c q : ℝ) :
    latticeEnergy E c q * latticeVelocity E c q = c ^ 2 * Real.sin q * Real.cos q := by
  have h : latticeEnergy E c q ≠ 0 := ne_of_gt (energy_pos hE c (Real.sin q))
  unfold latticeVelocity
  field_simp

theorem hasDerivAt_latticeEnergy {E : ℝ} (hE : 0 < E) (c q : ℝ) :
    HasDerivAt (latticeEnergy E c) (latticeVelocity E c q) q := by
  have hrad : E ^ 2 + c ^ 2 * Real.sin q ^ 2 ≠ 0 := by
    have hs := sq_pos_of_pos hE
    have hm := mul_nonneg (sq_nonneg c) (sq_nonneg (Real.sin q))
    positivity
  have hd := (((Real.hasDerivAt_sin q).pow 2).const_mul (c ^ 2)).const_add (E ^ 2)
  convert hd.sqrt hrad using 1 <;>
    simp only [latticeEnergy, energy, latticeVelocity, Pi.pow_apply]
  ring

theorem deriv_latticeEnergy {E : ℝ} (hE : 0 < E) (c q : ℝ) :
    deriv (latticeEnergy E c) q = latticeVelocity E c q :=
  (hasDerivAt_latticeEnergy hE c q).deriv

theorem hasDerivAt_latticeVelocity_zero {E : ℝ} (hE : 0 < E) (c : ℝ) :
    HasDerivAt (latticeVelocity E c) (c ^ 2 / E) 0 := by
  have hd := (((Real.hasDerivAt_cos 0).mul_const (c ^ 2)).mul
    (Real.hasDerivAt_sin 0)).div (hasDerivAt_latticeEnergy hE c 0)
    (ne_of_gt (energy_pos hE c (Real.sin 0)))
  convert hd using 1 <;>
    simp [latticeVelocity, latticeEnergy, rest_energy (le_of_lt hE)]
  field_simp

theorem latticeEnergy_rest_curvature {E : ℝ} (hE : 0 < E) (c : ℝ) :
    latticeEnergy E c 0 * deriv (deriv (latticeEnergy E c)) 0 = c ^ 2 := by
  have heq : deriv (latticeEnergy E c) = latticeVelocity E c :=
    funext (deriv_latticeEnergy hE c)
  rw [heq, (hasDerivAt_latticeVelocity_zero hE c).deriv]
  simp only [latticeEnergy, Real.sin_zero, rest_energy (le_of_lt hE)]
  exact mul_div_cancel₀ _ (ne_of_gt hE)

theorem latticeVelocity_error_bound (E c q : ℝ) :
    |latticeVelocity E c q - coreVelocity E c (Real.sin q)| ≤
      q ^ 2 / 2 * |coreVelocity E c (Real.sin q)| := by
  rw [latticeVelocity_correction, ← sub_one_mul, abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  rw [abs_of_nonpos (sub_nonpos.mpr (Real.cos_le_one q))]
  linarith [Real.one_sub_sq_div_two_le_cos (x := q)]

theorem common_baseline_cancels (K Eg Ee c p : ℝ) :
    (K + energy Ee c p) - (K + energy Eg c p) = clockGap Eg Ee c p := by
  unfold clockGap
  ring

theorem lattice_clock_strict_slowing {Eg Ee c q : ℝ} (hg : 0 < Eg)
    (hge : Eg < Ee) (hc : 0 < c) (hq : Real.sin q ≠ 0) :
    0 < clockRatio Eg Ee c (Real.sin q) ∧ clockRatio Eg Ee c (Real.sin q) < 1 :=
  clockRatio_strict_slowing hg hge hc hq

end RecognitionPhysics.Quantum.RecognitionFirst.NativeMassShellClock
