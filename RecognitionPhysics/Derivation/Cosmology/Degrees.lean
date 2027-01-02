import RecognitionPhysics.Derivation.Cosmology.Bath

/-!
# Can entropy alone determine both fermion counts?

Let e be the number of coupled fermionic degrees at the start, n the number
already decoupled. The two photon polarizations remain. Work in the ideal
model of Bath. No assumption about which particle multiplets can exist enters
the arithmetic classification below.
-/

namespace RecognitionPhysics.Derivation.Cosmology.Degrees

open RecognitionPhysics.Cosmology.EntropyPerPhoton
open RecognitionPhysics.Derivation.Cosmology.Radiation
open RecognitionPhysics.Derivation.Cosmology.Bath

noncomputable section

def coupled (e : ℕ) (V T : ℝ) : ℝ :=
  V * (gPhoton * entropy bose T + e * entropy fermi T)

def perPhoton (n : ℕ) (T U : ℝ) : ℝ :=
  (gPhoton * entropy bose T + n * entropy fermi U) / photons T

def cooling (e : ℕ) : ℝ := 16 / (16 + 7 * (e : ℝ))

theorem specializes (V T U : ℝ) :
    coupled 4 V T = initial V T ∧ perPhoton 6 T U = ratio T U := by
  norm_num [coupled, initial, gElectron, perPhoton, ratio, gNeutrino]

theorem cooling_pos (e : ℕ) : 0 < cooling e := by unfold cooling; positivity

theorem balance_iff (e : ℕ) {V₀ V T₀ T U : ℝ}
    (hV : 0 < V) (hT₀ : 0 < T₀) (hT : 0 < T) (hr : V₀ * T₀ ^ 3 = V * U ^ 3) :
    coupled e V₀ T₀ = finalPhotons V T ↔ (U / T) ^ 3 = cooling e := by
  have hd : 0 < 16 + 7 * (e : ℝ) := by positivity
  have he : coupled e V₀ T₀ - finalPhotons V T =
      V * (Real.pi ^ 2 / 180) * T ^ 3 *
        (((U / T) ^ 3 * (16 + 7 * (e : ℝ))) - 16) := by
    rw [coupled, finalPhotons, fermi_entropy hT₀, entropy_eq hT₀, entropy_eq hT]
    norm_num [gPhoton]
    rw [div_pow]
    field_simp
    linear_combination 360 * (16 + 7 * (e : ℝ)) * hr
  have h : 0 < V * (Real.pi ^ 2 / 180) * T ^ 3 := by positivity
  rw [← sub_eq_zero, he, mul_eq_zero, or_iff_right h.ne', sub_eq_zero, cooling,
    eq_div_iff hd.ne']

/-- A single entropy ratio measures only a product of count and temperature. -/
theorem ratio_iff_product (n : ℕ) {T U : ℝ} (hT : 0 < T) (hU : 0 < U) :
    perPhoton n T U = entropyPerPhoton ↔ 11 * (n : ℝ) * (U / T) ^ 3 = 24 := by
  have hz := zeta3_pos
  have h : perPhoton n T U - entropyPerPhoton =
      7 * Real.pi ^ 4 / (3960 * zeta3) * (11 * (n : ℝ) * (U / T) ^ 3 - 24) := by
    rw [perPhoton, fermi_entropy hU, entropy_eq hU, entropy_eq hT, photons_eq hT]
    norm_num [entropyPerPhoton, gPhoton]
    field_simp
    ring
  have hp : 0 < 7 * Real.pi ^ 4 / (3960 * zeta3) := by positivity
  rw [← sub_eq_zero, h, mul_eq_zero, or_iff_right hp.ne', sub_eq_zero]

theorem same_iff (e n : ℕ) :
    11 * (n : ℝ) * cooling e = 24 ↔ 22 * n = 48 + 21 * e := by
  have hd : 0 < 16 + 7 * (e : ℝ) := by positivity
  rw [cooling, ← mul_div_assoc, div_eq_iff hd.ne']
  have h : 22 * n = 48 + 21 * e ↔ 22 * (n : ℝ) = 48 + 21 * e := by norm_cast
  rw [h]
  constructor <;> intro hx <;> linarith

theorem family (e n : ℕ) :
    22 * n = 48 + 21 * e ↔ ∃ k : ℕ, e = 4 + 22 * k ∧ n = 6 + 21 * k := by
  constructor
  · intro h
    exact ⟨e / 22, by omega, by omega⟩
  · rintro ⟨k, rfl, rfl⟩
    omega

theorem counts_iff (e n : ℕ) {V₀ V T₀ T U : ℝ}
    (hV : 0 < V) (hT₀ : 0 < T₀) (hT : 0 < T) (hU : 0 < U)
    (hr : V₀ * T₀ ^ 3 = V * U ^ 3)
    (he : coupled e V₀ T₀ = finalPhotons V T) :
    perPhoton n T U = entropyPerPhoton ↔ ∃ k : ℕ, e = 4 + 22 * k ∧ n = 6 + 21 * k := by
  rw [ratio_iff_product n hT hU, (balance_iff e hV hT₀ hT hr).mp he,
    same_iff, family]

/-- A separate temperature reading breaks the ambiguity. -/
theorem identified (e n : ℕ) {V₀ V T₀ T U : ℝ}
    (hV : 0 < V) (hT₀ : 0 < T₀) (hT : 0 < T) (hU : 0 < U)
    (hr : V₀ * T₀ ^ 3 = V * U ^ 3)
    (he : coupled e V₀ T₀ = finalPhotons V T) :
    (perPhoton n T U = entropyPerPhoton ∧ (U / T) ^ 3 = 4 / 11) ↔ e = 4 ∧ n = 6 := by
  have hd : 0 < 16 + 7 * (e : ℝ) := by positivity
  have hc : cooling e = 4 / 11 ↔ e = 4 := by
    rw [cooling, div_eq_div_iff hd.ne' (by norm_num)]
    have h : e = 4 ↔ (e : ℝ) = 4 := by norm_cast
    rw [h]
    constructor <;> intro hx <;> linarith
  rw [counts_iff e n hV hT₀ hT hU hr he, (balance_iff e hV hT₀ hT hr).mp he, hc]
  constructor
  · rintro ⟨⟨k, hk, hn⟩, heq⟩
    omega
  · rintro ⟨rfl, rfl⟩
    exact ⟨⟨0, rfl, rfl⟩, rfl⟩

/-- Each candidate has a positive realization with both conservation equations.
No feasibility statement about the particle content of nature follows. -/
theorem attained (k : ℕ) : ∃ V₀ U : ℝ, 0 < V₀ ∧ 0 < U ∧
    V₀ * (1 : ℝ) ^ 3 = 1 * U ^ 3 ∧
    coupled (4 + 22 * k) V₀ 1 = finalPhotons 1 1 ∧
    perPhoton (6 + 21 * k) 1 U = entropyPerPhoton := by
  let e := 4 + 22 * k
  have hp := cooling_pos e
  let U := cooling e ^ ((3 : ℝ)⁻¹)
  have hu : U ^ 3 = cooling e := Real.rpow_inv_natCast_pow hp.le (by decide : 3 ≠ 0)
  have hU : 0 < U := Real.rpow_pos_of_pos hp _
  have hr : cooling e * (1 : ℝ) ^ 3 = 1 * U ^ 3 := by rw [hu]; ring
  have hi : (0 : ℝ) < 1 := zero_lt_one
  have he := (balance_iff e hi hi hi hr).mpr (by simpa using hu)
  exact ⟨cooling e, U, hp, hU, hr, he,
    (counts_iff e _ hi hi hi hU hr he).mpr ⟨k, rfl, rfl⟩⟩

end

end RecognitionPhysics.Derivation.Cosmology.Degrees
