import Mathlib
import RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum.BodyFour

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RecognitionPhysics.Derivation.Foundation.TurningKept

open RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum
open RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum
open RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum
open RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum
open Filter Topology Matrix

def sq3 (n : Fin 3 → ℝ) : ℝ := ∑ a, n a ^ 2

def quart (n : Fin 3 → ℝ) : ℝ := ∑ a, n a ^ 4

def IsAxis (n : Fin 3 → ℝ) : Prop :=
  (n 0 ^ 2 = 1 ∧ n 1 = 0 ∧ n 2 = 0) ∨ (n 0 = 0 ∧ n 1 ^ 2 = 1 ∧ n 2 = 0) ∨ (n 0 = 0 ∧ n 1 = 0 ∧ n 2 ^ 2 = 1)

theorem sq3_eq (n : Fin 3 → ℝ) : sq3 n = n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 := by simp [sq3, Fin.sum_univ_three]

theorem quart_eq (n : Fin 3 → ℝ) : quart n = n 0 ^ 4 + n 1 ^ 4 + n 2 ^ 4 := by simp [quart, Fin.sum_univ_three]

theorem sq_sq3 (n : Fin 3 → ℝ) :
    sq3 n ^ 2 = quart n + 2 * (n 0 ^ 2 * n 1 ^ 2 + n 0 ^ 2 * n 2 ^ 2 + n 1 ^ 2 * n 2 ^ 2) := by
  rw [sq3_eq, quart_eq]; ring

theorem quart_le_one (n : Fin 3 → ℝ) (hn : sq3 n = 1) : quart n ≤ 1 := by
  have h := sq_sq3 n
  rw [hn] at h
  nlinarith [mul_nonneg (sq_nonneg (n 0)) (sq_nonneg (n 1)), mul_nonneg (sq_nonneg (n 0)) (sq_nonneg (n 2)),
    mul_nonneg (sq_nonneg (n 1)) (sq_nonneg (n 2))]

theorem third_le_quart (n : Fin 3 → ℝ) (hn : sq3 n = 1) : 1 / 3 ≤ quart n := by
  rw [sq3_eq] at hn
  rw [quart_eq]
  nlinarith [sq_nonneg (n 0 ^ 2 - n 1 ^ 2), sq_nonneg (n 0 ^ 2 - n 2 ^ 2), sq_nonneg (n 1 ^ 2 - n 2 ^ 2)]

theorem axis_of_quart_one (n : Fin 3 → ℝ) (hn : sq3 n = 1) (h4 : quart n = 1) : IsAxis n := by
  have h := sq_sq3 n
  rw [hn, h4] at h
  have hs : n 0 ^ 2 * n 1 ^ 2 + n 0 ^ 2 * n 2 ^ 2 + n 1 ^ 2 * n 2 ^ 2 = 0 := by linarith
  have p01 := mul_nonneg (sq_nonneg (n 0)) (sq_nonneg (n 1))
  have p02 := mul_nonneg (sq_nonneg (n 0)) (sq_nonneg (n 2))
  have p12 := mul_nonneg (sq_nonneg (n 1)) (sq_nonneg (n 2))
  have h01 : n 0 ^ 2 * n 1 ^ 2 = 0 := by linarith
  have h02 : n 0 ^ 2 * n 2 ^ 2 = 0 := by linarith
  have h12 : n 1 ^ 2 * n 2 ^ 2 = 0 := by linarith
  rw [sq3_eq] at hn
  unfold IsAxis
  by_cases hx : n 0 = 0
  · rcases mul_eq_zero.mp h12 with hy | hz
    · have hy' : n 1 = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp hy
      right; right; refine ⟨hx, hy', ?_⟩; rw [hx, hy'] at hn; linarith
    · have hz' : n 2 = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp hz
      right; left; refine ⟨hx, ?_, hz'⟩; rw [hx, hz'] at hn; linarith
  · have hx2 : n 0 ^ 2 ≠ 0 := pow_ne_zero 2 hx
    have hy : n 1 = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp ((mul_eq_zero.mp h01).resolve_left hx2)
    have hz : n 2 = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp ((mul_eq_zero.mp h02).resolve_left hx2)
    left; refine ⟨?_, hy, hz⟩; rw [hy, hz] at hn; linarith

theorem quart_single (j : Fin 3) : quart (Pi.single j 1) = 1 := by
  fin_cases j <;> simp [quart_eq]

theorem sq3_single (j : Fin 3) : sq3 (Pi.single j 1) = 1 := by
  fin_cases j <;> simp [sq3_eq]

theorem cube_only (g : Matrix (Fin 3) (Fin 3) ℝ) (hlen : ∀ n, sq3 (g *ᵥ n) = sq3 n)
    (hkeep : ∀ n, sq3 n = 1 → quart (g *ᵥ n) = quart n) (j : Fin 3) : IsAxis (fun a => g a j) := by
  have hcol : g *ᵥ Pi.single j 1 = fun a => g a j := by
    rw [Matrix.mulVec_single_one]; rfl
  have h1 := hkeep (Pi.single j 1) (sq3_single j)
  have h2 := hlen (Pi.single j 1)
  rw [hcol, quart_single] at h1
  rw [hcol, sq3_single] at h2
  exact axis_of_quart_one _ h2 h1

def signedPerm (σ : Equiv.Perm (Fin 3)) (s : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun a j => if a = σ j then s j else 0

theorem signedPerm_mulVec (σ : Equiv.Perm (Fin 3)) (s n : Fin 3 → ℝ) (a : Fin 3) :
    (signedPerm σ s *ᵥ n) a = s (σ.symm a) * n (σ.symm a) := by
  simp only [Matrix.mulVec, dotProduct, signedPerm, ite_mul, zero_mul]
  have : ∀ j : Fin 3, (a = σ j) ↔ (j = σ.symm a) := by
    intro j; constructor
    · rintro rfl; simp
    · rintro rfl; simp
  simp_rw [this]
  simp

theorem signed_perm_keeps_quart (σ : Equiv.Perm (Fin 3)) (s : Fin 3 → ℝ) (hs : ∀ j, s j ^ 2 = 1) (n : Fin 3 → ℝ) :
    quart (signedPerm σ s *ᵥ n) = quart n := by
  unfold quart
  simp_rw [signedPerm_mulVec]
  rw [Equiv.sum_comp σ.symm (fun j => (s j * n j) ^ 4)]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have h4 : s j ^ 4 = 1 := by rw [show s j ^ 4 = (s j ^ 2) ^ 2 by ring, hs j]; norm_num
  rw [mul_pow, h4, one_mul]

theorem turn_kept_long_wave (m : ℝ) (hm : 0 < m) (g : Matrix (Fin 3) (Fin 3) ℝ) (hlen : ∀ n, sq3 (g *ᵥ n) = sq3 n)
    (n : Fin 3 → ℝ) (hn : sq3 n = 1) :
    Tendsto (fun s : ℝ => ((2 * waveRate m (fun a => s * (g *ᵥ n) a)) ^ 2 - (2 * waveRate m (fun a => s * n a)) ^ 2) / s ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
  have hgn : sq3 (g *ᵥ n) = 1 := by rw [hlen, hn]
  have h1 := body_dir m hm (g *ᵥ n) (by rw [← sq3_eq]; exact hgn)
  have h2 := body_dir m hm n (by rw [← sq3_eq]; exact hn)
  have h := h1.sub h2
  rw [sub_self] at h
  refine h.congr (fun s => ?_)
  ring

theorem turn_departure (m : ℝ) (hm : 0 < m) (g : Matrix (Fin 3) (Fin 3) ℝ) (hlen : ∀ n, sq3 (g *ᵥ n) = sq3 n)
    (n : Fin 3 → ℝ) (hn : sq3 n = 1) :
    Tendsto (fun s : ℝ => ((2 * waveRate m (fun a => s * (g *ᵥ n) a)) ^ 2 - (2 * waveRate m (fun a => s * n a)) ^ 2) / s ^ 4)
      (𝓝[>] 0) (𝓝 (bodyK m * (quart (g *ᵥ n) - quart n))) := by
  have hgn : sq3 (g *ᵥ n) = 1 := by rw [hlen, hn]
  have h := body_four m hm (g *ᵥ n) n (by rw [← sq3_eq]; exact hgn) (by rw [← sq3_eq]; exact hn)
  rw [quart_eq, quart_eq]
  exact h

theorem off_cube_not_kept (m : ℝ) (hm : 0 < m) (hm2 : m ≤ 2) (g : Matrix (Fin 3) (Fin 3) ℝ)
    (hlen : ∀ n, sq3 (g *ᵥ n) = sq3 n) (j : Fin 3) (hj : ¬ IsAxis (fun a => g a j)) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ),
      waveRate m (fun a => s * (g *ᵥ Pi.single j 1) a) ≠ waveRate m (fun a => s * (Pi.single j 1 : Fin 3 → ℝ) a) := by
  have hcol : g *ᵥ Pi.single j 1 = fun a => g a j := by
    rw [Matrix.mulVec_single_one]; rfl
  have hq : quart (g *ᵥ Pi.single j 1) ≠ 1 := by
    intro h1
    apply hj
    have hl := hlen (Pi.single j 1)
    rw [sq3_single, hcol] at hl
    rw [hcol] at h1
    exact axis_of_quart_one _ hl h1
  have hK : bodyK m ≠ 0 := (bodyK_neg m hm hm2).ne
  have hL : bodyK m * (quart (g *ᵥ Pi.single j 1) - quart (Pi.single j 1)) ≠ 0 := by
    rw [quart_single]
    exact mul_ne_zero hK (sub_ne_zero.mpr hq)
  have ht := turn_departure m hm g hlen (Pi.single j 1) (sq3_single j)
  filter_upwards [ht.eventually_ne hL] with s hs heq
  apply hs
  rw [heq, sub_self, zero_div]

end RecognitionPhysics.Derivation.Foundation.TurningKept
