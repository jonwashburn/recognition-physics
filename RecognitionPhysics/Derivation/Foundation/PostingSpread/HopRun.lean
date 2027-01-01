import Mathlib
import RecognitionPhysics.Derivation.Foundation.PostingSpread.ReachTail
import RecognitionPhysics.Derivation.Foundation.PostingSpread.MeansAlongRun

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Foundation.PostingSpread

open Matrix

variable {n : ℕ}

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

noncomputable def hopRunMat (κ ħ t : ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  NormedSpace.exp ℝ (t • hopOff κ ħ)

noncomputable def entryCLM (i c : Fin (n + 1)) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => M i c
      map_add' := fun M N => rfl
      map_smul' := fun r M => rfl }

theorem entryCLM_apply (i c : Fin (n + 1)) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) : entryCLM i c M = M i c := rfl

theorem hopRunMat_entry (κ ħ t : ℝ) (i c : Fin (n + 1)) :
    hopRunMat (n := n) κ ħ t i c = ∑' k, ((t ^ k / k.factorial : ℝ) : ℂ) * (hopOff κ ħ ^ k) i c := by
  unfold hopRunMat
  rw [NormedSpace.exp_eq_tsum]
  have hs := NormedSpace.expSeries_summable' (𝕂 := ℝ) (t • hopOff (n := n) κ ħ)
  have h := (entryCLM i c).map_tsum hs
  rw [entryCLM_apply] at h
  beta_reduce
  rw [h]
  congr 1
  funext k
  rw [entryCLM_apply, smul_pow, Matrix.smul_apply, Matrix.smul_apply]
  simp only [Complex.real_smul]
  push_cast
  ring

noncomputable def hopTurn (κ ħ t : ℝ) : ℂ := Complex.exp (-((2 * κ * t / ħ : ℝ) : ℂ) * Complex.I)

noncomputable def hopRun (κ ħ : ℝ) (c : Fin (n + 1)) (t : ℝ) : Fin (n + 1) → ℂ :=
  fun i => hopTurn κ ħ t * hopRunMat κ ħ t i c

theorem hopRun_far_le (κ ħ t : ℝ) (c i : Fin (n + 1)) :
    ‖hopRun κ ħ c t i‖ ≤
      (2 * |κ / ħ| * |t|) ^ cellDist i c / (cellDist i c).factorial * Real.exp (2 * |κ / ħ| * |t|) := by
  have hn : ‖hopTurn κ ħ t‖ = 1 := by
    unfold hopTurn
    have : -((2 * κ * t / ħ : ℝ) : ℂ) * Complex.I = ((-(2 * κ * t / ħ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this]; exact Complex.norm_exp_ofReal_mul_I _
  unfold hopRun
  rw [norm_mul, hn, one_mul, hopRunMat_entry]
  exact hop_series_entry_le κ ħ t i c

theorem shift_as_sum (v : Fin (n + 1) → ℂ) (i : Fin (n + 1)) :
    shift v i = ∑ j : Fin (n + 1), if (j : ℤ) + 1 = (i : ℤ) then v j else 0 := by
  refine Fin.cases ?_ (fun k => ?_) i
  · rw [shift_zero]
    symm
    refine Finset.sum_eq_zero (fun j _ => ?_)
    have : ¬ ((j : ℤ) + 1 = ((0 : Fin (n + 1)) : ℤ)) := by simp; omega
    rw [if_neg this]
  · rw [shift_succ, Finset.sum_eq_single k.castSucc]
    · rw [if_pos (by simp)]
    · intro j _ hj
      have : ¬ ((j : ℤ) + 1 = ((k.succ : Fin (n + 1)) : ℤ)) := by
        intro h; apply hj; ext; simp at h ⊢; omega
      rw [if_neg this]
    · simp

theorem shiftBack_as_sum (v : Fin (n + 1) → ℂ) (i : Fin (n + 1)) :
    shiftBack v i = ∑ j : Fin (n + 1), if (j : ℤ) = (i : ℤ) + 1 then v j else 0 := by
  refine Fin.lastCases ?_ (fun k => ?_) i
  · rw [shiftBack_last]
    symm
    refine Finset.sum_eq_zero (fun j _ => ?_)
    have : ¬ ((j : ℤ) = ((Fin.last n : Fin (n + 1)) : ℤ) + 1) := by
      have := j.isLt; simp; omega
    rw [if_neg this]
  · rw [shiftBack_castSucc, Finset.sum_eq_single k.succ]
    · rw [if_pos (by simp)]
    · intro j _ hj
      have : ¬ ((j : ℤ) = ((k.castSucc : Fin (n + 1)) : ℤ) + 1) := by
        intro h; apply hj; ext; simp at h ⊢; omega
      rw [if_neg this]
    · simp

theorem hopOff_mulVec (κ ħ : ℝ) (v : Fin (n + 1) → ℂ) (i : Fin (n + 1)) :
    ∑ j, hopOff κ ħ i j * v j = Complex.I * κ / ħ * (shift v i + shiftBack v i) := by
  rw [shift_as_sum, shiftBack_as_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp only [hopOff, cellDist]
  by_cases h1 : (j : ℤ) + 1 = (i : ℤ)
  · have h2 : ¬ ((j : ℤ) = (i : ℤ) + 1) := by omega
    have h3 : Int.natAbs ((i : ℤ) - (j : ℤ)) = 1 := by omega
    rw [if_pos h3, if_pos h1, if_neg h2]; ring
  · by_cases h2 : (j : ℤ) = (i : ℤ) + 1
    · have h3 : Int.natAbs ((i : ℤ) - (j : ℤ)) = 1 := by omega
      rw [if_pos h3, if_neg h1, if_pos h2]; ring
    · have h3 : ¬ Int.natAbs ((i : ℤ) - (j : ℤ)) = 1 := by omega
      rw [if_neg h3, if_neg h1, if_neg h2]; ring

theorem hopTurn_deriv (κ ħ t : ℝ) :
    HasDerivAt (hopTurn κ ħ) (hopTurn κ ħ t * (-((2 * κ / ħ : ℝ) : ℂ) * Complex.I)) t := by
  unfold hopTurn
  have hlin : HasDerivAt (fun s : ℝ => ((2 * κ * s / ħ : ℝ) : ℂ)) ((2 * κ / ħ : ℝ) : ℂ) t := by
    have := ((hasDerivAt_id t).const_mul (2 * κ / ħ)).ofReal_comp
    convert this using 1
    · funext s; simp only [Function.comp, id]; push_cast; ring
    · push_cast; ring
  have := (hlin.neg.mul_const Complex.I).cexp
  convert this using 1

theorem hopRun_moves (κ ħ : ℝ) (hħ : ħ ≠ 0) (c : Fin (n + 1)) (t : ℝ) :
    HasDerivAt (hopRun κ ħ c) (-(Complex.I / ħ) • hopL κ (hopRun κ ħ c t)) t := by
  have hħ' : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  have hM : HasDerivAt (fun s => hopRunMat (n := n) κ ħ s) (hopOff κ ħ * hopRunMat κ ħ t) t :=
    hasDerivAt_exp_smul_const' (𝕂 := ℝ) (hopOff κ ħ) t
  refine hasDerivAt_pi.2 (fun i => ?_)
  have hE : HasDerivAt (fun s => hopRunMat (n := n) κ ħ s i c) ((hopOff κ ħ * hopRunMat κ ħ t : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) i c) t := by
    have := (entryCLM i c).hasFDerivAt.comp_hasDerivAt t hM
    simpa [entryCLM_apply] using this
  have hP := (hopTurn_deriv κ ħ t).mul hE
  convert hP using 1

  set v : Fin (n + 1) → ℂ := fun j => hopRunMat κ ħ t j c
  have hcol : (hopOff κ ħ * hopRunMat κ ħ t : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) i c = Complex.I * κ / ħ * (shift v i + shiftBack v i) := by
    rw [Matrix.mul_apply]; exact hopOff_mulVec κ ħ v i
  have hrun : hopRun κ ħ c t = hopTurn κ ħ t • v := by funext j; rfl
  rw [hcol, hrun]
  simp only [hopL, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply, Pi.smul_apply, Pi.sub_apply,
    smul_eq_mul, map_smul, shiftL, shiftBackL, LinearMap.coe_mk, AddHom.coe_mk]
  push_cast
  field_simp
  ring

end RecognitionPhysics.Derivation.Foundation.PostingSpread
