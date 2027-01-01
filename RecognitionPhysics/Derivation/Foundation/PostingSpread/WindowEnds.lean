import Mathlib
import RecognitionPhysics.Derivation.Foundation.PostingSpread.MeansAlongRun

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Foundation.PostingSpread

open ComplexConjugate

variable {n : ℕ}

def endReadFun (j : Fin (n + 1)) (ψ : Fin (n + 1) → ℂ) : Fin (n + 1) → ℂ := fun i => if i = j then ψ i else 0

def endRead (j : Fin (n + 1)) : (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ) where
  toFun := endReadFun j
  map_add' u v := by funext i; simp only [endReadFun, Pi.add_apply]; split_ifs <;> simp
  map_smul' c u := by funext i; simp only [endReadFun, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp

theorem shiftL_apply (ψ : Fin (n + 1) → ℂ) : shiftL ψ = shift ψ := rfl
theorem shiftBackL_apply (ψ : Fin (n + 1) → ℂ) : shiftBackL ψ = shiftBack ψ := rfl
theorem endRead_apply (j : Fin (n + 1)) (ψ : Fin (n + 1) → ℂ) : endRead j ψ = endReadFun j ψ := rfl
theorem placeL_apply (ψ : Fin (n + 1) → ℂ) : placeL ψ = placeRead ψ := rfl

theorem shift_shiftBack (ψ : Fin (n + 1) → ℂ) : shift (shiftBack ψ) = ψ - endReadFun 0 ψ := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [endReadFun]
  · have hne : j.succ ≠ 0 := Fin.succ_ne_zero j
    simp only [shift_succ, Pi.sub_apply, endReadFun, hne, if_false, sub_zero]
    rw [shiftBack_castSucc]

theorem shiftBack_shift (ψ : Fin (n + 1) → ℂ) : shiftBack (shift ψ) = ψ - endReadFun (Fin.last n) ψ := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [endReadFun]
  · have hne : j.castSucc ≠ Fin.last n := (Fin.castSucc_lt_last j).ne
    simp only [shiftBack_castSucc, Pi.sub_apply, endReadFun, hne, if_false, sub_zero]
    rw [shift_succ]

theorem window_hop_speed (κ ħ : ℝ) (hħ : ħ ≠ 0) :
    (Complex.I / ħ) • (hopL (n := n) κ * speedL κ ħ - speedL κ ħ * hopL κ) =
      ((2 * κ ^ 2 / ħ ^ 2 : ℝ) : ℂ) • (endRead 0 - endRead (Fin.last n)) := by
  have hħ' : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  refine LinearMap.ext (fun ψ => funext (fun i => ?_))
  have h1 : shift (shiftBack ψ) i = ψ i - endReadFun 0 ψ i := congrFun (shift_shiftBack ψ) i
  have h2 : shiftBack (shift ψ) i = ψ i - endReadFun (Fin.last n) ψ i := congrFun (shiftBack_shift ψ) i
  simp only [hopL, speedL, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply, LinearMap.id_apply,
    map_sub, map_smul, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, shiftL_apply, shiftBackL_apply, endRead_apply]
  rw [h1, h2]
  push_cast
  field_simp
  ring_nf
  simp only [Complex.I_sq]
  ring_nf

theorem ip_endRead_right (j : Fin (n + 1)) (u φ : Fin (n + 1) → ℂ) : ip u (endReadFun j φ) = conj (u j) * φ j := by
  unfold ip endReadFun
  simp only [mul_ite, mul_zero]
  rw [Finset.sum_ite_eq']
  simp

theorem ip_endRead_self (j : Fin (n + 1)) (ψ : Fin (n + 1) → ℂ) :
    ip ψ (endRead j ψ) = ((‖ψ j‖ ^ 2 : ℝ) : ℂ) := by
  rw [endRead_apply, ip_endRead_right, Complex.conj_mul']
  push_cast; ring

theorem place_end_reads (r : ℂ) :
    placeL (n := n) * (r • (endRead 0 - endRead (Fin.last n))) + (r • (endRead 0 - endRead (Fin.last n))) * placeL =
      -((2 * n : ℂ) * r) • endRead (Fin.last n) := by
  refine LinearMap.ext (fun ψ => funext (fun i => ?_))
  simp only [LinearMap.add_apply, Module.End.mul_apply, LinearMap.smul_apply, LinearMap.sub_apply, map_sub, map_smul,
    Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, placeL_apply, endRead_apply, endReadFun, placeRead]
  by_cases h0 : i = 0
  · subst h0
    by_cases hl : (0 : Fin (n + 1)) = Fin.last n
    · have hn : n = 0 := by
        have := congrArg Fin.val hl; simp at this; omega
      subst hn
      simp [place]
    · simp [hl, place]
  · by_cases hl : i = Fin.last n
    · subst hl
      simp [h0, place]
      ring
    · simp [h0, hl]

theorem window_cross (κ ħ : ℝ) (hħ : ħ ≠ 0) :
    (Complex.I / ħ) • (hopL (n := n) κ * (placeL * speedL κ ħ + speedL κ ħ * placeL) -
        (placeL * speedL κ ħ + speedL κ ħ * placeL) * hopL κ) =
      (2 : ℂ) • (speedL κ ħ * speedL κ ħ) -
        ((2 * n : ℂ) * ((2 * κ ^ 2 / ħ ^ 2 : ℝ) : ℂ)) • endRead (Fin.last n) := by
  set H := hopL (n := n) κ
  set V := speedL (n := n) κ ħ
  set X := placeL (n := n)
  have hX : (Complex.I / ħ) • (H * X - X * H) = V := by
    refine LinearMap.ext (fun ψ => ?_)
    have := hop_place_window κ ħ hħ ψ
    simpa [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply] using this
  have hQ := window_hop_speed (n := n) κ ħ hħ
  have alg : H * (X * V + V * X) - (X * V + V * X) * H =
      (H * X - X * H) * V + X * (H * V - V * H) + (H * V - V * H) * X + V * (H * X - X * H) := by
    simp only [mul_sub, sub_mul, mul_add, add_mul, mul_assoc]; abel
  rw [alg, smul_add, smul_add, smul_add, ← smul_mul_assoc, ← mul_smul_comm, ← smul_mul_assoc, ← mul_smul_comm, hX,
    hQ]
  have hp := place_end_reads (n := n) ((2 * κ ^ 2 / ħ ^ 2 : ℝ) : ℂ)
  have e : V * V + X * (((2 * κ ^ 2 / ħ ^ 2 : ℝ) : ℂ) • (endRead 0 - endRead (Fin.last n))) +
      (((2 * κ ^ 2 / ħ ^ 2 : ℝ) : ℂ) • (endRead 0 - endRead (Fin.last n))) * X + V * V =
      (2 : ℂ) • (V * V) + (X * (((2 * κ ^ 2 / ħ ^ 2 : ℝ) : ℂ) • (endRead 0 - endRead (Fin.last n))) +
        (((2 * κ ^ 2 / ħ ^ 2 : ℝ) : ℂ) • (endRead 0 - endRead (Fin.last n))) * X) := by
    rw [two_smul]; abel
  rw [e, hp, sub_eq_add_neg]
  congr 1
  refine LinearMap.ext (fun ψ => funext (fun i => ?_))
  simp

noncomputable def crossL (κ ħ : ℝ) : (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ) := placeL * speedL κ ħ + speedL κ ħ * placeL

noncomputable def speedSqL (κ ħ : ℝ) : (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ) := speedL κ ħ * speedL κ ħ

noncomputable def hopChangeL (κ ħ : ℝ) (A : (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ)) :
    (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ) := (Complex.I / (ħ : ℂ)) • (hopL κ * A - A * hopL κ)

theorem mean_run_apply {κ ħ : ℝ} (A : (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ)) (ψ : ℝ → Fin (n + 1) → ℂ) (t : ℝ)
    (hψ : HasDerivAt ψ (-(Complex.I / ħ) • hopL κ (ψ t)) t) :
    HasDerivAt (fun s => ip (ψ s) (A (ψ s))) (ip (ψ t) (hopChangeL κ ħ A (ψ t))) t := by
  have := mean_run (κ := κ) A ψ t hψ
  simpa [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply] using this

theorem cross_mean_moves {κ ħ : ℝ} (hħ : ħ ≠ 0) (ψ : ℝ → Fin (n + 1) → ℂ) (t : ℝ)
    (hψ : HasDerivAt ψ (-(Complex.I / ħ) • hopL κ (ψ t)) t) :
    HasDerivAt (fun s => ip (ψ s) (crossL κ ħ (ψ s)))
      (2 * ip (ψ t) (speedL κ ħ (speedL κ ħ (ψ t))) -
        (2 * n : ℂ) * ((2 * κ ^ 2 / ħ ^ 2 : ℝ) : ℂ) * ((‖ψ t (Fin.last n)‖ ^ 2 : ℝ) : ℂ)) t := by
  have h := mean_run_apply (κ := κ) (crossL κ ħ) ψ t hψ
  rw [hopChangeL, crossL, window_cross κ ħ hħ] at h
  convert h using 1
  rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply, ip_sub_right, ip_smul_right, ip_smul_right,
    ip_endRead_self, Module.End.mul_apply]

theorem speedSq_mean_kept_when_ends_empty {κ ħ : ℝ} (hħ : ħ ≠ 0) (ψ : ℝ → Fin (n + 1) → ℂ) (t : ℝ)
    (hψ : HasDerivAt ψ (-(Complex.I / ħ) • hopL κ (ψ t)) t) (h0 : ψ t 0 = 0) (hn : ψ t (Fin.last n) = 0) :
    HasDerivAt (fun s => ip (ψ s) (speedSqL κ ħ (ψ s))) 0 t := by
  have h := mean_run_apply (κ := κ) (speedSqL κ ħ) ψ t hψ
  rw [hopChangeL, speedSqL] at h
  have alg : (Complex.I / (ħ : ℂ)) • (hopL (n := n) κ * (speedL κ ħ * speedL κ ħ) - speedL κ ħ * speedL κ ħ * hopL κ) =
      (Complex.I / (ħ : ℂ)) • (hopL (n := n) κ * speedL κ ħ - speedL κ ħ * hopL κ) * speedL κ ħ +
        speedL κ ħ * ((Complex.I / (ħ : ℂ)) • (hopL (n := n) κ * speedL κ ħ - speedL κ ħ * hopL κ)) := by
    rw [smul_mul_assoc, mul_smul_comm, ← smul_add]
    congr 1
    simp only [mul_sub, sub_mul, mul_assoc]; abel
  rw [alg, window_hop_speed κ ħ hħ] at h
  convert h using 1
  have hE : (endRead (n := n) 0 - endRead (Fin.last n)) (ψ t) = 0 := by
    funext i
    simp only [LinearMap.sub_apply, endRead_apply, endReadFun, Pi.sub_apply, Pi.zero_apply]
    split_ifs with ha hb hb <;> simp_all
  simp only [LinearMap.add_apply, Module.End.mul_apply, LinearMap.smul_apply, map_smul, hE, smul_zero, map_zero,
    add_zero, ip_smul_right]
  rw [LinearMap.sub_apply, ip_sub_right, endRead_apply, endRead_apply, ip_endRead_right, ip_endRead_right, h0, hn]
  simp

end RecognitionPhysics.Derivation.Foundation.PostingSpread
