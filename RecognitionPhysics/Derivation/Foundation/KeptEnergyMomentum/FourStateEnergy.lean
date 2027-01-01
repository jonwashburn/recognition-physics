import Mathlib
import RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum.AdditiveReading
import RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum.CornerTransfer

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum

open Matrix Filter Topology
noncomputable section

theorem turn_unit (θ : ℝ) : star (Complex.exp ((θ : ℂ) * Complex.I)) * Complex.exp ((θ : ℂ) * Complex.I) = 1 := by
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  simp [Complex.conj_ofReal]

theorem turn_step_keeps {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (hU : Uᴴ * U = 1) (θ e : Fin n → ℝ) :
    (U * diagonal (fun j => Complex.exp ((θ j : ℂ) * Complex.I)) * Uᴴ)ᴴ * (U * diagonal (fun j => ((e j : ℝ) : ℂ)) * Uᴴ) *
        (U * diagonal (fun j => Complex.exp ((θ j : ℂ) * Complex.I)) * Uᴴ) =
      U * diagonal (fun j => ((e j : ℝ) : ℂ)) * Uᴴ := by
  set D := diagonal (fun j => Complex.exp ((θ j : ℂ) * Complex.I)) with hD
  set E := diagonal (fun j => ((e j : ℝ) : ℂ)) with hE
  have hUU : ∀ X : Matrix (Fin n) (Fin n) ℂ, Uᴴ * (U * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hU, Matrix.one_mul]
  have h1 : (U * D * Uᴴ)ᴴ = U * Dᴴ * Uᴴ := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hDED : Dᴴ * (E * D) = E := by
    rw [hD, hE, diagonal_conjTranspose, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1
    funext j
    simp only [Pi.star_apply]
    rw [mul_comm ((e j : ℝ) : ℂ), ← mul_assoc, turn_unit, one_mul]
  rw [h1]
  simp only [Matrix.mul_assoc, hUU]
  rw [show Dᴴ * (E * (D * Uᴴ)) = (Dᴴ * (E * D)) * Uᴴ by simp only [Matrix.mul_assoc], hDED]

theorem turn_step_commutes {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (hU : Uᴴ * U = 1) (θ e : Fin n → ℝ) :
    (U * diagonal (fun j => Complex.exp ((θ j : ℂ) * Complex.I)) * Uᴴ) * (U * diagonal (fun j => ((e j : ℝ) : ℂ)) * Uᴴ) =
      (U * diagonal (fun j => ((e j : ℝ) : ℂ)) * Uᴴ) * (U * diagonal (fun j => Complex.exp ((θ j : ℂ) * Complex.I)) * Uᴴ) := by
  have hUU : ∀ X : Matrix (Fin n) (Fin n) ℂ, Uᴴ * (U * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hU, Matrix.one_mul]
  simp only [Matrix.mul_assoc, hUU]
  rw [← Matrix.mul_assoc (diagonal _) (diagonal _), ← Matrix.mul_assoc (diagonal _) (diagonal _),
    diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 3
  funext j
  ring

theorem turn_step_keeps_state {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (hU : Uᴴ * U = 1) (θ e : Fin n → ℝ)
    (ψ : Matrix (Fin n) (Fin 1) ℂ) :
    ((U * diagonal (fun j => Complex.exp ((θ j : ℂ) * Complex.I)) * Uᴴ) * ψ)ᴴ * (U * diagonal (fun j => ((e j : ℝ) : ℂ)) * Uᴴ) *
        ((U * diagonal (fun j => Complex.exp ((θ j : ℂ) * Complex.I)) * Uᴴ) * ψ) =
      ψᴴ * (U * diagonal (fun j => ((e j : ℝ) : ℂ)) * Uᴴ) * ψ := by
  rw [conjTranspose_mul]
  have h := turn_step_keeps U hU θ e
  calc ψᴴ * (U * diagonal (fun j => Complex.exp ((θ j : ℂ) * Complex.I)) * Uᴴ)ᴴ * (U * diagonal (fun j => ((e j : ℝ) : ℂ)) * Uᴴ) *
        ((U * diagonal (fun j => Complex.exp ((θ j : ℂ) * Complex.I)) * Uᴴ) * ψ)
      = ψᴴ * ((U * diagonal (fun j => Complex.exp ((θ j : ℂ) * Complex.I)) * Uᴴ)ᴴ *
          (U * diagonal (fun j => ((e j : ℝ) : ℂ)) * Uᴴ) *
          (U * diagonal (fun j => Complex.exp ((θ j : ℂ) * Complex.I)) * Uᴴ)) * ψ := by
        simp only [Matrix.mul_assoc]
    _ = ψᴴ * (U * diagonal (fun j => ((e j : ℝ) : ℂ)) * Uᴴ) * ψ := by rw [h]

theorem energy_of_factor (energy : ℝ → ℝ) (c : ℝ) (hc : ∀ x, 0 < x → energy x = c * (-Real.log x)) (r : ℝ) :
    energy (Real.exp (-(2 * r))) = c * (2 * r) := by
  rw [hc _ (Real.exp_pos _), Real.log_exp, neg_neg]

theorem restQ_five_add (m : ℝ) : restQ (5 + m) = Real.sqrt (9 + m) := by
  unfold restQ
  congr 1
  ring

theorem rest_energy_closed (energy : ℝ → ℝ) (c : ℝ) (hc : ∀ x, 0 < x → energy x = c * (-Real.log x)) (m : ℝ)
    (hm : 0 ≤ m) :
    energy (waveFactor m 0) = 2 * c * Real.log ((5 + m) / (2 + Real.sqrt (9 + m))) ∧
      energy (restDoublerFactor m 0) = 2 * c * Real.log ((5 + m) / (Real.sqrt (9 + m) - 2)) := by
  obtain ⟨ha2, hb2, hapos, -, hbpos, -⟩ := rest_factors_are_the_dispersions m hm
  have hx : (0 : ℝ) < 5 + m := by linarith
  have hq := restQ_gt (5 + m) hx
  rw [restQ_five_add] at hq
  constructor
  · rw [← ha2, hc _ hapos, Real.log_pow]
    unfold restRootA
    rw [restQ_five_add, Real.log_div (by positivity) hx.ne', Real.log_div hx.ne' (by positivity)]
    push_cast
    ring
  · rw [← hb2, hc _ hbpos, show restRootB (5 + m) ^ 2 = ((Real.sqrt (9 + m) - 2) / (5 + m)) ^ 2 by
      unfold restRootB
      rw [restQ_five_add]
      ring, Real.log_pow]
    rw [Real.log_div (by linarith) hx.ne', Real.log_div hx.ne' (by linarith)]
    push_cast
    ring

theorem corner_energy (energy : ℝ → ℝ) (c : ℝ) (hc : ∀ x, 0 < x → energy x = c * (-Real.log x)) (m : ℝ)
    (hm : -3 < m) :
    energy (waveFactor m cornerK) = c * Real.log (11 + m) ∧
      energy (restDoublerFactor m cornerK) = c * Real.log (11 + m) := by
  obtain ⟨hu, hl, hpos, -⟩ := cornerFactor_is_the_dispersions m hm
  have e : c * -Real.log (11 + m)⁻¹ = c * Real.log (11 + m) := by rw [Real.log_inv, neg_neg]
  refine ⟨?_, ?_⟩
  · unfold waveFactor waveRate
    rw [hu, hc _ hpos, e]
  · unfold restDoublerFactor
    rw [hl, hc _ hpos, e]

theorem face_energy (energy : ℝ → ℝ) (c : ℝ) (hc : ∀ x, 0 < x → energy x = c * (-Real.log x)) (m : ℝ)
    (hm : -3 < m) :
    energy (waveFactor m faceK) = c * Real.log (9 + m) ∧
      energy (restDoublerFactor m faceK) = c * Real.log (9 + m) := by
  obtain ⟨hu, hl, hpos, -⟩ := faceFactor_is_the_dispersions m hm
  have e : c * -Real.log (9 + m)⁻¹ = c * Real.log (9 + m) := by rw [Real.log_inv, neg_neg]
  refine ⟨?_, ?_⟩
  · unfold waveFactor waveRate
    rw [hu, hc _ hpos, e]
  · unfold restDoublerFactor
    rw [hl, hc _ hpos, e]

theorem four_state_energy (energy : ℝ → ℝ) (h : EnergyIsTheAdditiveReading energy) :
    ∃ c : ℝ,
      (∀ x, 0 < x → energy x = c * (-Real.log x)) ∧
      (∀ x y, 0 < x → 0 < y → energy (x * y) = energy x + energy y) ∧
      (∀ m k, energy (waveFactor m k) = c * (2 * waveRate m k)) ∧
      (∀ m k, energy (restDoublerFactor m k) = c * (2 * rate (lowerRoot m k))) ∧
      (∀ m, 0 ≤ m → energy (waveFactor m 0) = 2 * c * Real.log ((5 + m) / (2 + Real.sqrt (9 + m))) ∧
        energy (restDoublerFactor m 0) = 2 * c * Real.log ((5 + m) / (Real.sqrt (9 + m) - 2))) ∧
      (∀ m, -3 < m → energy (waveFactor m cornerK) = c * Real.log (11 + m) ∧
        energy (restDoublerFactor m cornerK) = c * Real.log (11 + m)) ∧
      (∀ m, -3 < m → energy (waveFactor m faceK) = c * Real.log (9 + m) ∧
        energy (restDoublerFactor m faceK) = c * Real.log (9 + m)) ∧
      (∀ (d : Fin 3 → ℝ) (μ : ℝ), Tendsto (fun t => (energy (waveFactor (t * μ) (fun j => t * d j)) / t) ^ 2) (𝓝[>] 0)
        (𝓝 (c ^ 2 * (d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 + (μ / 3) ^ 2)))) ∧
      (∀ (m : ℝ) (n : ℕ) (U : Matrix (Fin n) (Fin n) ℂ) (ks : Fin n → Fin 3 → ℝ), Uᴴ * U = 1 →
        let S := U * diagonal (fun j => Complex.exp (((-energy (waveFactor m (ks j)) : ℝ) : ℂ) * Complex.I)) * Uᴴ
        let H := U * diagonal (fun j => ((c * (2 * waveRate m (ks j)) : ℝ) : ℂ)) * Uᴴ
        Sᴴ * H * S = H ∧ S * H = H * S ∧
          ∀ ψ : Matrix (Fin n) (Fin 1) ℂ, (S * ψ)ᴴ * H * (S * ψ) = ψᴴ * H * ψ) := by
  have hc : ∀ x, 0 < x → energy x = energy (Real.exp (-1)) * (-Real.log x) :=
    fun x hx => energy_is_rate_of_additive energy h x hx
  refine ⟨energy (Real.exp (-1)), hc, h.1, fun m k => energy_of_factor energy _ hc _,
    fun m k => energy_of_factor energy _ hc _, fun m hm => rest_energy_closed energy _ hc m hm,
    fun m hm => corner_energy energy _ hc m hm, fun m hm => face_energy energy _ hc m hm, fun d μ => ?_, ?_⟩
  · have hw : ∀ m k, energy (waveFactor m k) = energy (Real.exp (-1)) * (2 * waveRate m k) :=
      fun m k => energy_of_factor energy _ hc _
    refine ((long_wave_dispersion d μ).const_mul (energy (Real.exp (-1)) ^ 2)).congr (fun t => ?_)
    rw [hw]
    ring
  intro m n U ks hU S H
  exact ⟨turn_step_keeps U hU (fun j => -energy (waveFactor m (ks j)))
      (fun j => energy (Real.exp (-1)) * (2 * waveRate m (ks j))),
    turn_step_commutes U hU (fun j => -energy (waveFactor m (ks j)))
      (fun j => energy (Real.exp (-1)) * (2 * waveRate m (ks j))),
    fun ψ => turn_step_keeps_state U hU (fun j => -energy (waveFactor m (ks j)))
      (fun j => energy (Real.exp (-1)) * (2 * waveRate m (ks j))) ψ⟩

end

end RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum
