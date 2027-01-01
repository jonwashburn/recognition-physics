import Mathlib
import RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum.RingTicks
import RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum.FrequencySum

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum

open Matrix Finset Filter Topology

noncomputable section

variable {n : ℕ}

def ringTickSq (N k : ℕ) : ℝ := 2 - 2 * Real.cos (2 * Real.pi * k / N)

theorem ringTickSq_nonneg (N k : ℕ) : 0 ≤ ringTickSq N k := by
  unfold ringTickSq
  have := Real.cos_le_one (2 * Real.pi * k / N)
  linarith

theorem det_spectral (U : Matrix (Fin n) (Fin n) ℝ) (hU : U * Uᵀ = 1) (a : Fin n → ℝ) (s : ℝ) :
    det (U * diagonal a * Uᵀ + diagonal (fun _ => s)) = ∏ j, (a j + s) := by
  have hs : diagonal (fun _ : Fin n => s) = U * diagonal (fun _ => s) * Uᵀ := by
    have e : diagonal (fun _ : Fin n => s) = s • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      ext i j
      simp [diagonal_apply, one_apply]
    rw [e, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hU]
  have hsum : U * diagonal a * Uᵀ + diagonal (fun _ => s) = U * diagonal (fun j => a j + s) * Uᵀ := by
    conv_lhs => rw [hs]
    rw [← Matrix.add_mul, ← Matrix.mul_add, diagonal_add]
  rw [hsum, det_mul, det_mul, det_diagonal, det_transpose]
  have hd : det U * det U = 1 := by
    have := congrArg det hU
    rwa [det_mul, det_transpose, det_one] at this
  calc (det U * ∏ j, (a j + s)) * det U = (det U * det U) * ∏ j, (a j + s) := by ring
    _ = ∏ j, (a j + s) := by rw [hd, one_mul]

theorem mode_ring_log (N : ℕ) (hN : 0 < N) (ω E : ℝ) (hω : 0 < ω) (hE : 2 * Real.cosh E = 2 + ω ^ 2) :
    Real.log (2 * Real.cosh (N * E) - 2) = ∑ k ∈ range N, Real.log (ω ^ 2 + ringTickSq N k) := by
  rw [← ring_product N hN E, Real.log_prod]
  · refine Finset.sum_congr rfl (fun k _ => ?_)
    unfold ringTickSq
    rw [hE]
    ring_nf
  · intro k _
    have := ringTickSq_nonneg N k
    unfold ringTickSq at this
    rw [hE]
    have : 0 < ω ^ 2 := by positivity
    nlinarith [Real.cos_le_one (2 * Real.pi * k / N)]

theorem ring_plates (N : ℕ) (hN : 0 < N) (ω ω0 E E0 : Fin n → ℝ) (hω : ∀ j, 0 < ω j) (hω0 : ∀ j, 0 < ω0 j)
    (hE : ∀ j, 2 * Real.cosh (E j) = 2 + ω j ^ 2) (hE0 : ∀ j, 2 * Real.cosh (E0 j) = 2 + ω0 j ^ 2)
    (U U0 : Matrix (Fin n) (Fin n) ℝ) (hU : U * Uᵀ = 1) (hU0 : U0 * U0ᵀ = 1) :
    1 / (2 * (N : ℝ)) * ∑ j, (Real.log (2 * Real.cosh (N * E j) - 2) - Real.log (2 * Real.cosh (N * E0 j) - 2)) =
      1 / (2 * (N : ℝ)) * ∑ k ∈ range N,
        Real.log (det (1 + (U0 * diagonal (fun j => ω0 j ^ 2) * U0ᵀ + diagonal (fun _ => ringTickSq N k))⁻¹ *
          (U * diagonal (fun j => ω j ^ 2) * Uᵀ - U0 * diagonal (fun j => ω0 j ^ 2) * U0ᵀ))) := by
  congr 1
  have hpos : ∀ (w : ℝ), 0 < w → ∀ k, 0 < w ^ 2 + ringTickSq N k := fun w hw k => by
    have := ringTickSq_nonneg N k
    positivity

  have hk : ∀ k ∈ range N,
      Real.log (det (1 + (U0 * diagonal (fun j => ω0 j ^ 2) * U0ᵀ + diagonal (fun _ => ringTickSq N k))⁻¹ *
        (U * diagonal (fun j => ω j ^ 2) * Uᵀ - U0 * diagonal (fun j => ω0 j ^ 2) * U0ᵀ))) =
      ∑ j, Real.log (ω j ^ 2 + ringTickSq N k) - ∑ j, Real.log (ω0 j ^ 2 + ringTickSq N k) := by
    intro k _
    set A := U0 * diagonal (fun j => ω0 j ^ 2) * U0ᵀ + diagonal (fun _ => ringTickSq N k) with hA
    have hdA : det A = ∏ j, (ω0 j ^ 2 + ringTickSq N k) := det_spectral U0 hU0 _ _
    have hdK : det (U * diagonal (fun j => ω j ^ 2) * Uᵀ + diagonal (fun _ => ringTickSq N k)) = ∏ j, (ω j ^ 2 + ringTickSq N k) :=
      det_spectral U hU _ _
    have hApos : 0 < det A := by rw [hdA]; exact Finset.prod_pos (fun j _ => hpos (ω0 j) (hω0 j) k)
    have hratio := plates_det_ratio A (U * diagonal (fun j => ω j ^ 2) * Uᵀ - U0 * diagonal (fun j => ω0 j ^ 2) * U0ᵀ)
      (isUnit_iff_ne_zero.2 hApos.ne')
    have hsum : A + (U * diagonal (fun j => ω j ^ 2) * Uᵀ - U0 * diagonal (fun j => ω0 j ^ 2) * U0ᵀ) =
        U * diagonal (fun j => ω j ^ 2) * Uᵀ + diagonal (fun _ => ringTickSq N k) := by
      rw [hA]; abel
    rw [hsum, hdK] at hratio
    have hKpos : 0 < ∏ j, (ω j ^ 2 + ringTickSq N k) := Finset.prod_pos (fun j _ => hpos (ω j) (hω j) k)
    have hG : det (1 + A⁻¹ * (U * diagonal (fun j => ω j ^ 2) * Uᵀ - U0 * diagonal (fun j => ω0 j ^ 2) * U0ᵀ)) =
        (∏ j, (ω j ^ 2 + ringTickSq N k)) / det A := by
      rw [hratio]; field_simp
    rw [hG, Real.log_div hKpos.ne' hApos.ne', hdA, Real.log_prod (fun j _ => (hpos (ω j) (hω j) k).ne'),
      Real.log_prod (fun j _ => (hpos (ω0 j) (hω0 j) k).ne')]
  rw [Finset.sum_congr rfl hk, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_comm, Finset.sum_comm (s := range N)]
  congr 1
  · exact Finset.sum_congr rfl (fun j _ => mode_ring_log N hN (ω j) (E j) (hω j) (hE j))
  · exact Finset.sum_congr rfl (fun j _ => mode_ring_log N hN (ω0 j) (E0 j) (hω0 j) (hE0 j))

theorem ring_plates_limit (E E0 : Fin n → ℝ) (hE : ∀ j, 0 < E j) (hE0 : ∀ j, 0 < E0 j) :
    Tendsto (fun N : ℕ => 1 / (2 * (N : ℝ)) * ∑ j, (Real.log (2 * Real.cosh (N * E j) - 2) -
      Real.log (2 * Real.cosh (N * E0 j) - 2))) atTop (𝓝 (∑ j, (E j / 2 - E0 j / 2))) := by
  have h : ∀ j ∈ (Finset.univ : Finset (Fin n)), Tendsto (fun N : ℕ => 1 / (2 * (N : ℝ)) * Real.log (2 * Real.cosh (N * E j) - 2) -
      1 / (2 * (N : ℝ)) * Real.log (2 * Real.cosh (N * E0 j) - 2)) atTop (𝓝 (E j / 2 - E0 j / 2)) :=
    fun j _ => (ring_energy_limit (E j) (hE j)).sub (ring_energy_limit (E0 j) (hE0 j))
  refine (tendsto_finset_sum _ h).congr (fun N => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  ring

end

end RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum
