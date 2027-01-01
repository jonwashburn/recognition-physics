import Mathlib
import RecognitionPhysics.Derivation.Foundation.PostingSpread.OneCellRun

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Foundation.PostingSpread

open ComplexConjugate

variable {n : ℕ}

theorem shift_apply_val (ψ : Fin (n + 1) → ℂ) (i : Fin (n + 1)) :
    shift ψ i = if h : (i : ℕ) = 0 then 0 else ψ ⟨(i : ℕ) - 1, by omega⟩ := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · rw [shift_succ, dif_neg (by simp)]
    congr 1

theorem shiftBack_apply_val (ψ : Fin (n + 1) → ℂ) (i : Fin (n + 1)) :
    shiftBack ψ i = if h : (i : ℕ) < n then ψ ⟨(i : ℕ) + 1, by omega⟩ else 0 := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp
  · rw [shiftBack_castSucc, dif_pos (by simp)]
    congr 1

theorem oneCell_apply_val (c i : Fin (n + 1)) : oneCell c i = if (i : ℕ) = (c : ℕ) then 1 else 0 := by
  unfold oneCell
  simp [Fin.ext_iff]

theorem ip_oneCell_left (c : Fin (n + 1)) (v : Fin (n + 1) → ℂ) : ip (oneCell c) v = v c := by
  unfold ip oneCell
  simp [apply_ite]

theorem speedL_apply (κ ħ : ℝ) (ψ : Fin (n + 1) → ℂ) (i : Fin (n + 1)) :
    speedL κ ħ ψ i = Complex.I * κ / ħ * (shift ψ i - shiftBack ψ i) := by
  simp [speedL, shiftL_apply, shiftBackL_apply]

theorem placeL_oneCell (c : Fin (n + 1)) : placeL (oneCell c) = (place c : ℂ) • oneCell c := by
  funext i
  rw [placeL_apply]
  by_cases h : i = c
  · subst h; simp [placeRead]
  · simp [placeRead, oneCell, h]

theorem speedL_symm (κ ħ : ℝ) (u v : Fin (n + 1) → ℂ) : ip u (speedL κ ħ v) = ip (speedL κ ħ u) v := by
  have h1 : ip u (shift v) = ip (shiftBack u) v := (shiftBack_adjoint u v).symm
  have h2 : ip u (shiftBack v) = ip (shift u) v := by
    rw [ip_conj (shift u) v, ← shiftBack_adjoint, ← ip_conj]
  simp only [speedL, LinearMap.smul_apply, LinearMap.sub_apply, shiftL_apply, shiftBackL_apply, ip_smul_right,
    ip_smul_left, ip_sub_right, ip_sub_left, h1, h2]
  simp only [map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal]
  ring

theorem speed_oneCell_self (κ ħ : ℝ) (c : Fin (n + 1)) : speedL κ ħ (oneCell c) c = 0 := by
  rw [speedL_apply, shift_apply_val, shiftBack_apply_val]
  have a : ∀ h : ¬ (c : ℕ) = 0, oneCell c ⟨(c : ℕ) - 1, by omega⟩ = 0 := fun h => by
    rw [oneCell_apply_val, if_neg (by simp; omega)]
  have b : ∀ h : (c : ℕ) < n, oneCell c ⟨(c : ℕ) + 1, by omega⟩ = 0 := fun h => by
    rw [oneCell_apply_val, if_neg (by simp)]
  split_ifs with h0 hn hn
  · rw [b hn]; ring
  · ring
  · rw [a h0, b hn]; ring
  · rw [a h0]; ring

theorem speedSq_start (κ ħ : ℝ) (c : Fin (n + 1)) (hc0 : 0 < (c : ℕ)) (hcn : (c : ℕ) < n) :
    ip (oneCell c) (speedL κ ħ (speedL κ ħ (oneCell c))) = ((2 * κ ^ 2 / ħ ^ 2 : ℝ) : ℂ) := by
  rw [ip_oneCell_left, speedL_apply, shift_apply_val, shiftBack_apply_val, dif_neg (by omega), dif_pos hcn,
    speedL_apply, speedL_apply, shift_apply_val, shiftBack_apply_val, shift_apply_val, shiftBack_apply_val]
  have e1 : oneCell c ⟨(c : ℕ) - 1 + 1, by omega⟩ = 1 := by
    rw [oneCell_apply_val, if_pos (by simp; omega)]
  have e2 : oneCell c ⟨(c : ℕ) + 1 - 1, by omega⟩ = 1 := by
    rw [oneCell_apply_val, if_pos (by simp)]
  have e3 : ∀ h : ¬ ((c : ℕ) - 1 = 0), oneCell c ⟨(c : ℕ) - 1 - 1, by omega⟩ = 0 := fun h => by
    rw [oneCell_apply_val, if_neg (by simp; omega)]
  have e4 : ∀ h : (c : ℕ) + 1 < n, oneCell c ⟨(c : ℕ) + 1 + 1, by omega⟩ = 0 := fun h => by
    rw [oneCell_apply_val, if_neg (by simp only [Fin.val_mk]; omega)]
  rw [dif_pos (by omega : (c : ℕ) - 1 < n), dif_neg (by omega : ¬ ((c : ℕ) + 1 = 0)), e1, e2]
  have hA : (if h : (c : ℕ) - 1 = 0 then (0 : ℂ) else oneCell c ⟨(c : ℕ) - 1 - 1, by omega⟩) = 0 := by
    split_ifs with h
    · rfl
    · exact e3 h
  have hB : (if h : (c : ℕ) + 1 < n then oneCell c ⟨(c : ℕ) + 1 + 1, by omega⟩ else (0 : ℂ)) = 0 := by
    split_ifs with h
    · exact e4 h
    · rfl
  rw [hA, hB]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

theorem cross_start (κ ħ : ℝ) (c : Fin (n + 1)) : ip (oneCell c) (crossL κ ħ (oneCell c)) = 0 := by
  rw [ip_oneCell_left, crossL, LinearMap.add_apply, Module.End.mul_apply, Module.End.mul_apply, placeL_oneCell,
    map_smul, Pi.add_apply, placeL_apply, Pi.smul_apply, speed_oneCell_self]
  simp [placeRead, speed_oneCell_self]

theorem placeSq_start (c : Fin (n + 1)) : ip (oneCell c) (placeL (placeL (oneCell c))) = ((place c ^ 2 : ℝ) : ℂ) := by
  rw [ip_oneCell_left, placeL_oneCell, map_smul, placeL_oneCell]
  simp [oneCell]
  ring

end RecognitionPhysics.Derivation.Foundation.PostingSpread
