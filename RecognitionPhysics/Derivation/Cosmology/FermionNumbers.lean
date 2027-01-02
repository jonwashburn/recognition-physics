import RecognitionPhysics.Derivation.Cosmology.Degrees

/-!
# Particle number in the two-temperature bath

The public Fermi distribution describes an ideal massless species. Its
number moment and its energy moment have different temperature powers.
-/

noncomputable section

namespace RecognitionPhysics.Derivation.Cosmology.FermionNumbers

open MeasureTheory Set Radiation Bath Degrees RecognitionPhysics.Cosmology.EntropyPerPhoton

theorem number_integrable {T : ℝ} (hT : 0 < T) :
    IntegrableOn (bose 2 T) (Ioi 0) := by
  by_contra hn
  have h := bose_number hT
  rw [integral_undef hn] at h
  have hz := zeta3_pos
  exact (ne_of_lt (by positivity)) h

theorem fermi_number {U : ℝ} (hU : 0 < U) :
    ∫ x : ℝ in Ioi 0, fermi 2 U x = 3 / 4 * ∫ x : ℝ in Ioi 0, bose 2 U x := by
  have hh : 0 < U / 2 := by positivity
  have h : ∫ x : ℝ in Ioi 0, fermi 2 U x =
      ∫ x : ℝ in Ioi 0, bose 2 U x - 2 * bose 2 (U / 2) x :=
    setIntegral_congr_fun measurableSet_Ioi (fun x hx => Radiation.split hU hx 2)
  rw [h, integral_sub (number_integrable hU) ((number_integrable hh).const_mul 2),
    integral_const_mul, bose_number hU, bose_number hh]
  ring_nf

/-- Number density summed over n decoupled fermion degrees. -/
def population (n : ℕ) (U : ℝ) :=
  n * (∫ x : ℝ in Ioi 0, fermi 2 U x) / (2 * Real.pi ^ 2)

theorem population_eq (n : ℕ) {U : ℝ} (hU : 0 < U) :
    population n U = 3 * (n : ℝ) * zeta3 / (4 * Real.pi ^ 2) * U ^ 3 := by
  rw [population, fermi_number hU, bose_number hU]
  ring_nf

/-- Number conservation is a premise. For an empty species it is vacuous. -/
theorem conservation_iff (n : ℕ) {T₀ U : ℝ} (hT₀ : 0 < T₀) (hU : 0 < U)
    (V₀ V : ℝ) :
    V₀ * population n T₀ = V * population n U ↔
    n = 0 ∨ V₀ * T₀ ^ 3 = V * U ^ 3 := by
  by_cases h : n = 0
  · simp [h, population]
  have hz := zeta3_pos
  have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
  have hc : 0 < 3 * (n : ℝ) * zeta3 / (4 * Real.pi ^ 2) := by positivity
  rw [population_eq n hT₀, population_eq n hU, mul_left_comm V₀, mul_left_comm V,
    or_iff_right h]
  exact ⟨fun h => mul_left_cancel₀ hc.ne.symm h, fun h => by rw [h]⟩

def numberRatio (n : ℕ) (T U : ℝ) := population n U / photons T

def energyRatio (n : ℕ) (T U : ℝ) :=
  n * energy fermi U / (gPhoton * energy bose T)

theorem number_eq (n : ℕ) {T U : ℝ} (hT : 0 < T) (hU : 0 < U) :
    numberRatio n T U = 3 / 8 * n * (U / T) ^ 3 := by
  have hz := zeta3_pos
  rw [numberRatio, population_eq n hU, photons_eq hT]
  field_simp
  ring_nf

theorem energy_eq_ratio (n : ℕ) {T U : ℝ} (hT : 0 < T) (hU : 0 < U) :
    energyRatio n T U = 7 / 16 * n * (U / T) ^ 4 := by
  have hf : energy fermi U = 7 / 8 * energy bose U := by
    rw [energy, fermi_energy hU, energy]
    norm_num [fermionWeight]
    ring_nf
  rw [energyRatio, hf, Bath.energy_eq hU, Bath.energy_eq hT]
  norm_num [gPhoton]
  field_simp
  ring_nf

theorem entropy_iff_number (n : ℕ) {T U : ℝ} (hT : 0 < T) (hU : 0 < U) :
    perPhoton n T U = entropyPerPhoton ↔ numberRatio n T U = 9 / 11 := by
  rw [ratio_iff_product n hT hU, number_eq n hT hU]
  constructor <;> intro h <;> linarith

theorem relation (n : ℕ) {T U : ℝ} (hT : 0 < T) (hU : 0 < U) :
    energyRatio n T U = 7 / 6 * numberRatio n T U * (U / T) := by
  rw [energy_eq_ratio n hT hU, number_eq n hT hU]
  ring_nf

theorem energy_of_entropy (n : ℕ) {T U : ℝ} (hT : 0 < T) (hU : 0 < U)
    (hs : perPhoton n T U = entropyPerPhoton) :
    energyRatio n T U = 21 / 22 * (U / T) := by
  rw [relation n hT hU, (entropy_iff_number n hT hU).mp hs]
  ring_nf

end RecognitionPhysics.Derivation.Cosmology.FermionNumbers

end
