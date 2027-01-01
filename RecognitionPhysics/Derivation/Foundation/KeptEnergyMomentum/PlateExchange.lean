import Mathlib

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum

open Matrix Filter Topology

noncomputable section

variable {n : ℕ}

def plateV (a b : Fin n) (va vb : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  diagonal (fun i => if i = a then va else if i = b then vb else 0)

def plateP (a b : Fin n) : Matrix (Fin n) (Fin 2) ℝ := fun i k => if k = 0 then (if i = a then 1 else 0) else (if i = b then 1 else 0)

theorem plateV_eq (a b : Fin n) (hab : a ≠ b) (va vb : ℝ) :
    plateV a b va vb = plateP a b * diagonal ![va, vb] * (plateP a b)ᵀ := by
  ext i j
  simp only [plateV, plateP, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, Fin.sum_univ_two,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  by_cases hia : i = a
  · subst hia
    by_cases hj : i = j
    · subst hj; simp [hab]
    · simp [hab, hj, Ne.symm hj]
  · by_cases hib : i = b
    · subst hib
      by_cases hj : i = j
      · subst hj; simp [hia]
      · simp [hia, hj, Ne.symm hj]
    · simp [hia, hib]

theorem plates_det (G : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n) (hab : a ≠ b) (va vb : ℝ) :
    det (1 + G * plateV a b va vb) = (1 + G a a * va) * (1 + G b b * vb) - G a b * G b a * va * vb := by
  rw [plateV_eq a b hab, show G * (plateP a b * diagonal ![va, vb] * (plateP a b)ᵀ) =
    (G * plateP a b) * (diagonal ![va, vb] * (plateP a b)ᵀ) by simp only [Matrix.mul_assoc],
    Matrix.det_one_add_mul_comm, Matrix.det_fin_two]
  simp only [plateP, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, Fin.sum_univ_two, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply, Matrix.add_apply]
  simp [Finset.sum_ite_eq']
  ring

theorem plates_split (G : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n) (hab : a ≠ b) (va vb : ℝ)
    (ha : 1 + G a a * va ≠ 0) (hb : 1 + G b b * vb ≠ 0) (hga : G a a ≠ 0) (hgb : G b b ≠ 0) :
    det (1 + G * plateV a b va vb) = (1 + G a a * va) * (1 + G b b * vb) *
      (1 - (G a a * va / (1 + G a a * va)) * (G b b * vb / (1 + G b b * vb)) * (G a b * G b a / (G a a * G b b))) := by
  rw [plates_det G a b hab va vb]
  field_simp

theorem plates_on_a_line (G : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n) (hab : a ≠ b) (va vb g lam : ℝ) (d : ℕ)
    (hgaa : G a a = g) (hgbb : G b b = g) (hgab : G a b = g * lam ^ d) (hgba : G b a = g * lam ^ d)
    (ha : 1 + g * va ≠ 0) (hb : 1 + g * vb ≠ 0) :
    det (1 + G * plateV a b va vb) =
      (1 + g * va) * (1 + g * vb) * (1 - (g * va / (1 + g * va)) * (g * vb / (1 + g * vb)) * lam ^ (2 * d)) := by
  rw [plates_det G a b hab va vb, hgaa, hgbb, hgab, hgba]
  field_simp
  ring

theorem perfect_plate_response (g : ℝ) (hg : 0 < g) :
    Tendsto (fun v : ℝ => g * v / (1 + g * v)) atTop (𝓝 1) := by
  have h : Tendsto (fun v : ℝ => 1 - 1 / (1 + g * v)) atTop (𝓝 (1 - 0)) := by
    refine tendsto_const_nhds.sub ?_
    refine Tendsto.div_atTop tendsto_const_nhds ?_
    exact tendsto_atTop_add_const_left _ 1 (Tendsto.const_mul_atTop hg tendsto_id)
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with v hv
  have : 0 < 1 + g * v := by positivity
  field_simp
  ring

end

end RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum
