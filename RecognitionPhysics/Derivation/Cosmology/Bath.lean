import RecognitionPhysics.Derivation.Cosmology.Radiation

/-!
# Entropy per photon in an ideal decoupled bath

The radial phase density, the two occupation functions, the equation of state,
the species counts and the conservation assumptions are explicit inputs.
All temperatures and volumes in the physical interpretation are positive.
-/

namespace RecognitionPhysics.Derivation.Cosmology.Bath
open MeasureTheory Set
open RecognitionPhysics.Cosmology.EntropyPerPhoton
open RecognitionPhysics.Derivation.Cosmology.Radiation

noncomputable section

/-- Number density for the two photon polarizations in natural units. -/
def photons (T : ℝ) : ℝ :=
  gPhoton * (∫ x : ℝ in Ioi 0, bose 2 T x) / (2 * Real.pi ^ 2)

/-- Per-degree energy density in the ideal massless phase measure. -/
def energy (f : ℕ → ℝ → ℝ → ℝ) (T : ℝ) : ℝ :=
  (∫ x : ℝ in Ioi 0, f 3 T x) / (2 * Real.pi ^ 2)

/-- Per-degree entropy density, with pressure equal to one third of energy density. -/
def entropy (f : ℕ → ℝ → ℝ → ℝ) (T : ℝ) : ℝ :=
  (energy f T + energy f T / 3) / T

/-- Entropy in the coupled photon and electron sector at the initial temperature. -/
def initial (V T : ℝ) : ℝ := V * (gPhoton * entropy bose T + gElectron * entropy fermi T)

/-- Only photons remain coupled at the final temperature. -/
def finalPhotons (V T : ℝ) : ℝ := V * (gPhoton * entropy bose T)

/-- After decoupling, the neutrino bath has its own temperature U. -/
def ratio (T U : ℝ) : ℝ :=
  (gPhoton * entropy bose T + gNeutrino * entropy fermi U) / photons T

/-- Positive proportionality factor for a unit change of the cubed temperature ratio. -/
def slope : ℝ := 7 * Real.pi ^ 4 / (60 * zeta3)

theorem photons_eq {T : ℝ} (hT : 0 < T) :
    photons T = 2 * zeta3 / Real.pi ^ 2 * T ^ 3 := by
  rw [photons, bose_number hT]
  norm_num [gPhoton]
  ring

theorem photons_pos {T : ℝ} (hT : 0 < T) : 0 < photons T := by
  rw [photons_eq hT]
  have h := zeta3_pos
  positivity

theorem energy_eq {T : ℝ} (hT : 0 < T) :
    energy bose T = Real.pi ^ 2 / 30 * T ^ 4 := by
  rw [energy, bose_energy hT]
  field_simp
  ring

theorem entropy_eq {T : ℝ} (hT : 0 < T) :
    entropy bose T = 2 * Real.pi ^ 2 / 45 * T ^ 3 := by
  rw [entropy, energy_eq hT]
  field_simp
  ring

theorem fermi_entropy {T : ℝ} (hT : 0 < T) :
    entropy fermi T = 7 / 8 * entropy bose T := by
  unfold entropy energy
  rw [fermi_energy hT]
  norm_num [fermionWeight]
  ring

theorem slope_pos : 0 < slope := by
  have h := zeta3_pos
  unfold slope
  positivity

/-- Decoupled redshift converts the coupled-sector entropy change into a temperature test. -/
theorem balance {V₀ V T₀ T U : ℝ} (hT₀ : 0 < T₀) (hT : 0 < T)
    (hr : V₀ * T₀ ^ 3 = V * U ^ 3) :
    initial V₀ T₀ - finalPhotons V T =
      V * (11 * Real.pi ^ 2 / 45) * T ^ 3 * ((U / T) ^ 3 - 4 / 11) := by
  rw [initial, finalPhotons, fermi_entropy hT₀, entropy_eq hT₀, entropy_eq hT]
  norm_num [gElectron, gPhoton]
  rw [div_pow]
  field_simp
  linear_combination 88 * hr

theorem conserved_iff {V₀ V T₀ T U : ℝ} (hV : 0 < V) (hT₀ : 0 < T₀) (hT : 0 < T)
    (hr : V₀ * T₀ ^ 3 = V * U ^ 3) :
    initial V₀ T₀ = finalPhotons V T ↔ (U / T) ^ 3 = 4 / 11 := by
  have h : 0 < V * (11 * Real.pi ^ 2 / 45) * T ^ 3 := by positivity
  rw [← sub_eq_zero, balance hT₀ hT hr, mul_eq_zero, or_iff_right h.ne', sub_eq_zero]

/-- The predicted ratio has a signed linear error in the cubed temperature ratio. -/
theorem difference {T U : ℝ} (hT : 0 < T) (hU : 0 < U) :
    ratio T U - entropyPerPhoton = slope * ((U / T) ^ 3 - 4 / 11) := by
  have hz := zeta3_pos
  rw [ratio, fermi_entropy hU, entropy_eq hU, entropy_eq hT, photons_eq hT]
  norm_num [entropyPerPhoton, slope, gPhoton, gNeutrino]
  field_simp
  ring

theorem tolerance_iff {T U : ℝ} (hT : 0 < T) (hU : 0 < U) (ε : ℝ) :
    |ratio T U - entropyPerPhoton| ≤ ε ↔ |(U / T) ^ 3 - 4 / 11| ≤ ε / slope := by
  rw [difference hT hU, abs_mul, abs_of_pos slope_pos, le_div_iff₀ slope_pos, mul_comm]

theorem ratio_iff {T U : ℝ} (hT : 0 < T) (hU : 0 < U) :
    ratio T U = entropyPerPhoton ↔ (U / T) ^ 3 = 4 / 11 := by
  rw [← sub_eq_zero, difference hT hU, mul_eq_zero, or_iff_right slope_pos.ne', sub_eq_zero]

/-- With decoupled redshift supplied, the ratio recovers the bath entropy balance. -/
theorem ratio_iff_balance {V₀ V T₀ T U : ℝ}
    (hV : 0 < V) (hT₀ : 0 < T₀) (hT : 0 < T) (hU : 0 < U)
    (hr : V₀ * T₀ ^ 3 = V * U ^ 3) :
    ratio T U = entropyPerPhoton ↔ initial V₀ T₀ = finalPhotons V T :=
  (ratio_iff hT hU).trans (conserved_iff hV hT₀ hT hr).symm

theorem bounds {V₀ V T₀ T U : ℝ}
    (hV : 0 < V) (hT₀ : 0 < T₀) (hT : 0 < T) (hU : 0 < U)
    (hr : V₀ * T₀ ^ 3 = V * U ^ 3)
    (he : initial V₀ T₀ = finalPhotons V T) :
    7.0393 < ratio T U ∧ ratio T U < 7.0396 := by
  rw [(ratio_iff_balance hV hT₀ hT hU hr).mpr he]
  exact ⟨entropyPerPhoton_gt, entropyPerPhoton_lt⟩

end

end RecognitionPhysics.Derivation.Cosmology.Bath
