import Mathlib
import RecognitionPhysics.Derivation.Foundation.PostingSpread.TwoStepHop

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Foundation.PostingSpread

open ComplexConjugate

theorem twoStepNext_sum {J : ℕ} (θ₀ w dt : ℝ) (a : Fin J → ℂ) (p c : Fin J → ℤ → ℂ) (n : ℤ) :
    twoStepNext θ₀ w dt (fun m => ∑ j, a j * p j m) (fun m => ∑ j, a j * c j m) n =
      ∑ j, a j * twoStepNext θ₀ w dt (p j) (c j) n := by
  simp only [twoStepNext, Finset.mul_sum, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring_nf

noncomputable def tickFactor (φ : ℝ) : ℂ := Complex.exp (-(φ : ℂ) * Complex.I)

theorem tickFactor_ne_zero (φ : ℝ) : tickFactor φ ≠ 0 := Complex.exp_ne_zero _

theorem tickFactor_add_inv (φ : ℝ) : tickFactor φ + (tickFactor φ)⁻¹ = 2 * (Real.cos φ : ℂ) := by
  unfold tickFactor
  rw [← Complex.exp_neg]
  have : -(-(φ : ℂ) * Complex.I) = (φ : ℂ) * Complex.I := by ring
  rw [this]
  exact two_cos_eq φ

noncomputable def twoStepPacket {J : ℕ} (a : Fin J → ℂ) (k ε : Fin J → ℝ) (θ₀ : ℝ) (t n : ℤ) : ℂ :=
  ∑ j, a j * chainWave (tickFactor (θ₀ + ε j)) (k j) t n

theorem packet_solves {J : ℕ} (θ₀ w dt : ℝ) (a : Fin J → ℂ) (k ε : Fin J → ℝ)
    (h : ∀ j, Real.cos (θ₀ + ε j) = Real.cos θ₀ - w * dt ^ 2 * (1 - Real.cos (k j))) (t n : ℤ) :
    twoStepPacket a k ε θ₀ (t + 1) n =
      twoStepNext θ₀ w dt (twoStepPacket a k ε θ₀ (t - 1)) (twoStepPacket a k ε θ₀ t) n := by
  unfold twoStepPacket
  rw [twoStepNext_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  congr 1
  have hw := (wave_solves_iff θ₀ w dt (k j) (tickFactor_ne_zero (θ₀ + ε j))).2 (by
    rw [tickFactor_add_inv, h j]; push_cast; ring)
  exact hw t n

noncomputable def hopEnergy (κ k : ℝ) : ℝ := 2 * κ * (1 - Real.cos k)

noncomputable def hopPacket {J : ℕ} (a : Fin J → ℂ) (k : Fin J → ℝ) (κ ħ τ : ℝ) (n : ℤ) : ℂ :=
  ∑ j, a j * chainWave (tickFactor (hopEnergy κ (k j) * τ / ħ)) (k j) 1 n

theorem hopGen_sum {J : ℕ} (κ : ℝ) (a : Fin J → ℂ) (f : Fin J → ℤ → ℂ) (n : ℤ) :
    hopGen κ (fun m => ∑ j, a j * f j m) n = ∑ j, a j * hopGen κ (f j) n := by
  simp only [hopGen, Finset.mul_sum, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring_nf

theorem wave_deriv {J : ℕ} (a : Fin J → ℂ) (k : Fin J → ℝ) (κ ħ : ℝ) (hħ : ħ ≠ 0) (τ : ℝ) (n : ℤ) (j : Fin J) :
    HasDerivAt (fun s : ℝ => a j * chainWave (tickFactor (hopEnergy κ (k j) * s / ħ)) (k j) 1 n)
      (-(Complex.I / (ħ : ℂ)) * (a j * (((2 * κ * (1 - Real.cos (k j)) : ℝ) : ℂ) *
        chainWave (tickFactor (hopEnergy κ (k j) * τ / ħ)) (k j) 1 n))) τ := by
  have hħ' : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ

  set E := hopEnergy κ (k j)
  have hlin : HasDerivAt (fun s : ℝ => ((E * s / ħ : ℝ) : ℂ)) ((E / ħ : ℝ) : ℂ) τ := by
    have := ((hasDerivAt_id τ).const_mul (E / ħ)).ofReal_comp
    convert this using 1
    · funext s; simp only [Function.comp, id]; push_cast; ring
    · push_cast; ring
  have hexp := (hlin.neg.mul_const Complex.I).cexp
  have hw : HasDerivAt (fun s : ℝ => a j * chainWave (tickFactor (E * s / ħ)) (k j) 1 n)
      (a j * (Complex.exp (-((E * τ / ħ : ℝ) : ℂ) * Complex.I) * (-((E / ħ : ℝ) : ℂ) * Complex.I)) *
        Complex.exp ((k j * n : ℝ) * Complex.I)) τ := by
    have := (hexp.const_mul (a j)).mul_const (Complex.exp ((k j * n : ℝ) * Complex.I))
    convert this using 1
    funext s
    simp only [chainWave, tickFactor, zpow_one, Pi.neg_apply]
    ring
  convert hw using 1
  simp only [chainWave, tickFactor, zpow_one, E, hopEnergy]
  push_cast
  field_simp

theorem hop_packet_run {J : ℕ} (a : Fin J → ℂ) (k : Fin J → ℝ) (κ ħ : ℝ) (hħ : ħ ≠ 0) (τ : ℝ) (n : ℤ) :
    HasDerivAt (fun s => hopPacket a k κ ħ s n)
      (-(Complex.I / (ħ : ℂ)) * hopGen κ (hopPacket a k κ ħ τ) n) τ := by
  have hħ' : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  unfold hopPacket
  rw [hopGen_sum]
  simp only [hopGen_wave]
  rw [Finset.mul_sum]
  have hwave : ∀ j, HasDerivAt (fun s : ℝ => a j * chainWave (tickFactor (hopEnergy κ (k j) * s / ħ)) (k j) 1 n)
      (-(Complex.I / (ħ : ℂ)) * (a j * (((2 * κ * (1 - Real.cos (k j)) : ℝ) : ℂ) *
        chainWave (tickFactor (hopEnergy κ (k j) * τ / ħ)) (k j) 1 n))) τ := by
    intro j
    exact wave_deriv a k κ ħ hħ τ n j
  have key := HasDerivAt.sum (u := Finset.univ) (fun j _ => hwave j)
  convert key using 1
  funext s
  simp only [Finset.sum_apply]

theorem exp_I_sub_one_le (x : ℝ) : ‖Complex.exp ((x : ℂ) * Complex.I) - 1‖ ≤ |x| := by
  have h : ‖Complex.exp ((x : ℂ) * Complex.I) - 1‖ ^ 2 = 2 - 2 * Real.cos x := by
    rw [← Complex.normSq_eq_norm_sq, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
      Complex.I_im, Complex.one_re, Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.one_im]
    nlinarith [Real.sin_sq_add_cos_sq x]
  have hc := Real.one_sub_sq_div_two_le_cos (x := x)
  have h2 : ‖Complex.exp ((x : ℂ) * Complex.I) - 1‖ ^ 2 ≤ |x| ^ 2 := by
    rw [h, sq_abs]; linarith
  by_contra hcon
  push_neg at hcon
  have := mul_self_lt_mul_self (abs_nonneg x) hcon
  nlinarith

theorem packet_tracks_hop {J : ℕ} {θ₀ w dt ħ : ℝ} (hs : 0 < Real.sin θ₀) (hdt : 0 < dt) (hħ : 0 < ħ)
    (a : Fin J → ℂ) (k ε : Fin J → ℝ)
    (h : ∀ j, Real.cos (θ₀ + ε j) = Real.cos θ₀ - w * dt ^ 2 * (1 - Real.cos (k j))) (hε : ∀ j, |ε j| ≤ 1)
    (t n : ℤ) :
    ‖twoStepPacket a k ε θ₀ t n -
        tickFactor (θ₀ * t) * hopPacket a k (ħ * w * dt / (2 * Real.sin θ₀)) ħ (t * dt) n‖ ≤
      |(t : ℝ)| * ∑ j, ‖a j‖ * ε j ^ 2 / Real.sin θ₀ := by
  have hħ' : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ.ne'
  set κ := ħ * w * dt / (2 * Real.sin θ₀) with hκ
  unfold twoStepPacket hopPacket
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _ => ?_))
  set δ := ε j - hopEnergy κ (k j) * dt / ħ with hδdef

  have hδ : |δ| ≤ ε j ^ 2 / Real.sin θ₀ := by
    have hw := slow_wave_is_hop hs hdt hħ (h j) (hε j)
    have e : ħ * ε j / dt - 2 * (ħ * w * dt / (2 * Real.sin θ₀)) * (1 - Real.cos (k j)) = ħ / dt * δ := by
      rw [hδdef, ← hκ]; simp only [hopEnergy]; field_simp
    rw [e, abs_mul, abs_of_pos (by positivity : 0 < ħ / dt)] at hw
    have h1 : |δ| = ħ / dt * |δ| * (dt / ħ) := by field_simp
    have h2 : ħ * ε j ^ 2 / (dt * Real.sin θ₀) * (dt / ħ) = ε j ^ 2 / Real.sin θ₀ := by field_simp
    rw [h1, ← h2]
    exact mul_le_mul_of_nonneg_right hw (by positivity)

  set A : ℂ := ((-(θ₀ + ε j) * t : ℝ) : ℂ) * Complex.I
  set B : ℂ := ((δ * t : ℝ) : ℂ) * Complex.I
  have hfac : a j * chainWave (tickFactor (θ₀ + ε j)) (k j) t n -
      tickFactor (θ₀ * t) * (a j * chainWave (tickFactor (hopEnergy κ (k j) * (t * dt) / ħ)) (k j) 1 n) =
      a j * Complex.exp ((k j * n : ℝ) * Complex.I) * (Complex.exp A * (1 - Complex.exp B)) := by
    simp only [chainWave, tickFactor, zpow_one]
    rw [← Complex.exp_int_mul]
    have hA : ((t : ℤ) : ℂ) * (-((θ₀ + ε j : ℝ) : ℂ) * Complex.I) = A := by simp only [A]; push_cast; ring
    have hAB : -((θ₀ * t : ℝ) : ℂ) * Complex.I + -((hopEnergy κ (k j) * (t * dt) / ħ : ℝ) : ℂ) * Complex.I = A + B := by
      simp only [A, B, hδdef]; push_cast; field_simp; ring
    have hprod : Complex.exp (-((θ₀ * t : ℝ) : ℂ) * Complex.I) *
        Complex.exp (-((hopEnergy κ (k j) * (t * dt) / ħ : ℝ) : ℂ) * Complex.I) = Complex.exp A * Complex.exp B := by
      rw [← Complex.exp_add, ← Complex.exp_add, hAB]
    rw [hA]
    linear_combination (-(a j * Complex.exp ((k j * n : ℝ) * Complex.I))) * hprod
  rw [hfac, norm_mul, norm_mul, norm_mul]
  have hn1 : ‖Complex.exp ((k j * n : ℝ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hn2 : ‖Complex.exp A‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hn3 : ‖1 - Complex.exp B‖ ≤ |δ * t| := by
    rw [norm_sub_rev]; exact exp_I_sub_one_le _
  rw [abs_mul] at hn3
  rw [hn1, hn2, mul_one, one_mul]
  have ha := norm_nonneg (a j)
  have ht := abs_nonneg (t : ℝ)
  calc ‖a j‖ * ‖1 - Complex.exp B‖ ≤ ‖a j‖ * (|δ| * |(t : ℝ)|) := mul_le_mul_of_nonneg_left hn3 ha
    _ ≤ ‖a j‖ * (ε j ^ 2 / Real.sin θ₀ * |(t : ℝ)|) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hδ ht) ha
    _ = |(t : ℝ)| * (‖a j‖ * ε j ^ 2 / Real.sin θ₀) := by ring

theorem hop_energy_between {ħ w W dt : ℝ} (hħ : 0 < ħ) (hw : 0 < w) (hW : 0 < W) (hdt : 0 < dt) (hx : W * dt ≤ 1) :
    ħ * w / (2 * W) ≤ ħ * w * dt / (2 * Real.sin (W * dt)) ∧
      ħ * w * dt / (2 * Real.sin (W * dt)) ≤ ħ * w / (2 * W * (1 - (W * dt) ^ 2 / 4)) := by
  have hx0 : 0 < W * dt := by positivity
  have hle := Real.sin_le hx0.le
  have hgt := Real.sin_gt_sub_cube hx0 hx
  have hq : 0 < 1 - (W * dt) ^ 2 / 4 := by nlinarith
  have hspos : 0 < Real.sin (W * dt) := by nlinarith
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : ħ * w * (2 * Real.sin (W * dt)) ≤ ħ * w * (2 * (W * dt)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : W * dt * (1 - (W * dt) ^ 2 / 4) ≤ Real.sin (W * dt) := by nlinarith
    have : ħ * w * dt * (2 * W * (1 - (W * dt) ^ 2 / 4)) ≤ ħ * w * (2 * Real.sin (W * dt)) := by
      have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * ħ * w)
      nlinarith
    linarith

theorem hop_energy_free_body {ħ c m ℓ : ℝ} (hc : c ≠ 0) :
    ħ * (c ^ 2 / ℓ ^ 2) / (2 * (m * c ^ 2 / ħ)) = ħ ^ 2 / (2 * m * ℓ ^ 2) := by
  rcases eq_or_ne ħ 0 with rfl | hħ
  · simp
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  rcases eq_or_ne ℓ 0 with rfl | hℓ
  · simp
  field_simp

end RecognitionPhysics.Derivation.Foundation.PostingSpread
