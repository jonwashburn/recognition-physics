import RecognitionPhysics.Derivation.Foundation.NativePhotonAnnihilationEnergy

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonSourceForm

open NativePhotonPhysicalField NativePhotonPhysicalVacuum
open NativePhotonFockOperators NativePhotonWeightedInsertion NativePhotonAnnihilationEnergy
open scoped InnerProductSpace

noncomputable section

theorem compensated_nonneg_of_sq_le {E D x : ℝ}
    (hE : 0 ≤ E) (hD : 0 ≤ D) (hx : x ^ 2 ≤ E * D) :
    0 ≤ E + 2 * x + D := by
  have ha : |2 * x| ≤ E + D := by
    apply nonneg_le_nonneg_of_sq_le_sq (add_nonneg hE hD)
    nlinarith [sq_nonneg (E - D), sq_abs (2 * x)]
  have hb := neg_abs_le (2 * x)
  linarith

def sourceValue {CE : ℝ} (hCE : 0 ≤ CE) (z : Sector 1)
    (ψ : Carrier) (hψ : HasFiniteEnergy hCE ψ) : Carrier :=
  annihilation (energy hCE 1 z) ⟨ψ, finiteEnergy_mem_source_annihilation hCE z ψ hψ⟩

def sourcePairing {CE : ℝ} (hCE : 0 ≤ CE) (z : Sector 1)
    (ψ : Carrier) (hψ : HasFiniteEnergy hCE ψ) : ℝ :=
  (inner ℂ ψ (sourceValue hCE z ψ hψ)).re

theorem sourcePairing_sq_le {CE : ℝ} (hCE : 0 ≤ CE) (z : Sector 1)
    (ψ : Carrier) (hψ : HasFiniteEnergy hCE ψ) :
    sourcePairing hCE z ψ hψ ^ 2 ≤
      energyMoment hCE ψ * (‖sqrtOnePhoton hCE z‖ ^ 2 * ‖ψ‖ ^ 2) := by
  have h := (Complex.abs_re_le_norm (inner ℂ ψ (sourceValue hCE z ψ hψ))).trans
    (norm_inner_le_norm _ _)
  have hs := pow_le_pow_left₀ (abs_nonneg _) h 2
  have hb := mul_le_mul_of_nonneg_left
    (source_annihilation_norm_sq_le_energy hCE z ψ hψ) (sq_nonneg ‖ψ‖)
  change ‖ψ‖ ^ 2 * ‖sourceValue hCE z ψ hψ‖ ^ 2 ≤ _ at hb
  simp only [mul_pow, sq_abs] at hs
  change (inner ℂ ψ (sourceValue hCE z ψ hψ)).re ^ 2 ≤ _
  nlinarith

def compensatedEnergy {CE : ℝ} (hCE : 0 ≤ CE) (z : Sector 1)
    (q : ℝ) (ψ : Carrier) (hψ : HasFiniteEnergy hCE ψ) : ℝ :=
  energyMoment hCE ψ + 2 * q * sourcePairing hCE z ψ hψ +
    q ^ 2 * ‖sqrtOnePhoton hCE z‖ ^ 2 * ‖ψ‖ ^ 2

theorem compensatedEnergy_nonneg {CE : ℝ} (hCE : 0 ≤ CE) (z : Sector 1)
    (q : ℝ) (ψ : Carrier) (hψ : HasFiniteEnergy hCE ψ) :
    0 ≤ compensatedEnergy hCE z q ψ hψ := by
  have h := mul_le_mul_of_nonneg_left (sourcePairing_sq_le hCE z ψ hψ) (sq_nonneg q)
  have hx : (q * sourcePairing hCE z ψ hψ) ^ 2 ≤
      energyMoment hCE ψ * (q ^ 2 * ‖sqrtOnePhoton hCE z‖ ^ 2 * ‖ψ‖ ^ 2) := by
    nlinarith
  have hp := compensated_nonneg_of_sq_le (energyMoment_nonneg hCE ψ)
    (by positivity : 0 ≤ q ^ 2 * ‖sqrtOnePhoton hCE z‖ ^ 2 * ‖ψ‖ ^ 2) hx
  simpa only [compensatedEnergy, mul_assoc] using hp

theorem creation_re_inner_eq_annihilation (g : Sector 1) (ψ : Carrier)
    (hc : ψ ∈ (creation g).domain) (ha : ψ ∈ (annihilation g).domain) :
    (inner ℂ ψ (creation g ⟨ψ, hc⟩)).re =
      (inner ℂ ψ (annihilation g ⟨ψ, ha⟩)).re := by
  have h := NativePhotonFockShift.raising_isFormalAdjoint_lowering
    (fun n => NativePhotonCreation.createSector n g) ⟨ψ, hc⟩ ⟨ψ, ha⟩
  have hr := congrArg Complex.re h
  exact (inner_re_symm (𝕜 := ℂ) ψ (creation g ⟨ψ, hc⟩)).trans hr

theorem field_re_inner_eq_twice (g : Sector 1) (ψ : Carrier)
    (hc : ψ ∈ (creation g).domain) (ha : ψ ∈ (annihilation g).domain) :
    (inner ℂ ψ (creation g ⟨ψ, hc⟩ + annihilation g ⟨ψ, ha⟩)).re =
      2 * (inner ℂ ψ (annihilation g ⟨ψ, ha⟩)).re := by
  rw [inner_add_right, Complex.add_re, creation_re_inner_eq_annihilation g ψ hc ha]
  ring

end
end RecognitionPhysics.Derivation.Foundation.NativePhotonSourceForm
