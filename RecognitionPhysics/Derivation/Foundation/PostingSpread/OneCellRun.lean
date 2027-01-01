import Mathlib
import RecognitionPhysics.Derivation.Foundation.PostingSpread.HopRun
import RecognitionPhysics.Derivation.Foundation.PostingSpread.WindowEnds

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Foundation.PostingSpread

open ComplexConjugate

variable {n : ℕ}

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

theorem count_kept {κ ħ : ℝ} (ψ : ℝ → Fin (n + 1) → ℂ) (t : ℝ)
    (hψ : HasDerivAt ψ (-(Complex.I / ħ) • hopL κ (ψ t)) t) :
    HasDerivAt (fun s => ip (ψ s) (ψ s)) 0 t := by
  have h := mean_run (κ := κ) LinearMap.id ψ t hψ
  simp only [LinearMap.id_apply, sub_self, smul_zero] at h
  have h0 : ip (ψ t) (0 : Fin (n + 1) → ℂ) = 0 := by unfold ip; simp
  rwa [h0] at h

theorem hopRunMat_zero (κ ħ : ℝ) : hopRunMat (n := n) κ ħ 0 = 1 := by
  unfold hopRunMat; rw [zero_smul, NormedSpace.exp_zero]

theorem hopRun_zero (κ ħ : ℝ) (c : Fin (n + 1)) : hopRun κ ħ c 0 = fun i => if i = c then 1 else 0 := by
  funext i
  unfold hopRun hopTurn
  rw [hopRunMat_zero]
  simp [Matrix.one_apply]

theorem const_of_hasDerivAt_zero {f : ℝ → ℂ} (h : ∀ t, HasDerivAt f 0 t) (t : ℝ) : f t = f 0 :=
  is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt) (fun t => (h t).deriv) t 0

theorem hopRun_count (κ ħ : ℝ) (hħ : ħ ≠ 0) (c : Fin (n + 1)) (t : ℝ) : count (hopRun κ ħ c t) = 1 := by
  have hk := const_of_hasDerivAt_zero (f := fun s => ip (hopRun κ ħ c s) (hopRun κ ħ c s))
    (fun s => count_kept (κ := κ) _ s (hopRun_moves κ ħ hħ c s)) t
  simp only at hk
  rw [ip_self, ip_self, hopRun_zero] at hk
  have h1 : count (fun i : Fin (n + 1) => if i = c then (1 : ℂ) else 0) = 1 := by
    unfold count; simp [apply_ite]
  rw [h1] at hk
  exact_mod_cast hk

theorem hopRun_entry_le_one (κ ħ : ℝ) (hħ : ħ ≠ 0) (c : Fin (n + 1)) (t : ℝ) (i : Fin (n + 1)) :
    ‖hopRun κ ħ c t i‖ ≤ 1 := by
  have hc := hopRun_count κ ħ hħ c t
  have hle : ‖hopRun κ ħ c t i‖ ^ 2 ≤ count (hopRun κ ħ c t) := by
    unfold count
    exact Finset.single_le_sum (f := fun j => ‖hopRun κ ħ c t j‖ ^ 2) (fun _ _ => by positivity)
      (Finset.mem_univ i)
  rw [hc] at hle
  nlinarith [norm_nonneg (hopRun κ ħ c t i)]

theorem speed_mean_moves {κ ħ : ℝ} (hħ : ħ ≠ 0) (ψ : ℝ → Fin (n + 1) → ℂ) (t : ℝ)
    (hψ : HasDerivAt ψ (-(Complex.I / ħ) • hopL κ (ψ t)) t) :
    HasDerivAt (fun s => ip (ψ s) (speedL κ ħ (ψ s)))
      (((2 * κ ^ 2 / ħ ^ 2 : ℝ) : ℂ) * (((‖ψ t 0‖ ^ 2 : ℝ) : ℂ) - ((‖ψ t (Fin.last n)‖ ^ 2 : ℝ) : ℂ))) t := by
  have h := mean_run_apply (κ := κ) (speedL κ ħ) ψ t hψ
  rw [hopChangeL, window_hop_speed κ ħ hħ] at h
  convert h using 1
  rw [LinearMap.smul_apply, ip_smul_right, LinearMap.sub_apply, ip_sub_right, ip_endRead_self, ip_endRead_self]

theorem change_le {f f' : ℝ → ℂ} {C t : ℝ} (ht : 0 ≤ t) (hf : ∀ s, HasDerivAt f (f' s) s)
    (hb : ∀ s ∈ Set.Icc (0 : ℝ) t, ‖f' s‖ ≤ C) : ‖f t - f 0‖ ≤ C * t := by
  have := norm_image_sub_le_of_norm_deriv_le_segment' (f := f) (f' := f') (C := C) (a := 0) (b := t)
    (fun x _ => (hf x).hasDerivWithinAt) (fun x hx => hb x (Set.Ico_subset_Icc_self hx)) t
    (Set.right_mem_Icc.2 ht)
  simpa using this

theorem hopRun_zero_eq (κ ħ : ℝ) (c : Fin (n + 1)) : hopRun κ ħ c 0 = oneCell c := by
  rw [hopRun_zero]; rfl

theorem speed_mean_start (κ ħ : ℝ) (c : Fin (n + 1)) :
    ip (hopRun κ ħ c 0) (speedL κ ħ (hopRun κ ħ c 0)) = 0 := by
  rw [hopRun_zero_eq]
  simp only [speedL, LinearMap.smul_apply, LinearMap.sub_apply, shiftL, shiftBackL, LinearMap.coe_mk,
    AddHom.coe_mk]
  rw [ip_smul_right, ip_sub_right]
  have h1 : ip (oneCell c) (shift (oneCell c)) = 0 := oneCell_shiftRead c
  have h2 : ip (oneCell c) (shiftBack (oneCell c)) = 0 := by
    rw [ip_conj, shiftBack_adjoint, h1, map_zero]
  rw [h1, h2]; ring

theorem place_mean_start (κ ħ : ℝ) (c : Fin (n + 1)) :
    ip (hopRun κ ħ c 0) (placeL (hopRun κ ħ c 0)) = (place c : ℂ) := by
  rw [hopRun_zero_eq]
  have := ip_placeRead (oneCell c)
  rw [oneCell_meanPlace] at this
  exact this

theorem speed_mean_small {κ ħ η t : ℝ} (hħ : ħ ≠ 0) (ht : 0 ≤ t) (c : Fin (n + 1))
    (hend : ∀ s ∈ Set.Icc (0 : ℝ) t, ‖hopRun κ ħ c s 0‖ ≤ η ∧ ‖hopRun κ ħ c s (Fin.last n)‖ ≤ η) :
    ‖ip (hopRun κ ħ c t) (speedL κ ħ (hopRun κ ħ c t))‖ ≤ 2 * κ ^ 2 / ħ ^ 2 * η * t := by
  have h := change_le (C := 2 * κ ^ 2 / ħ ^ 2 * η) ht
    (fun s => speed_mean_moves hħ (hopRun κ ħ c) s (hopRun_moves κ ħ hħ c s)) (fun s hs => ?_)
  · rwa [speed_mean_start, sub_zero] at h
  · obtain ⟨h0, hn⟩ := hend s hs
    have e0 := hopRun_entry_le_one κ ħ hħ c s 0
    have en := hopRun_entry_le_one κ ħ hħ c s (Fin.last n)
    have hk : 0 ≤ 2 * κ ^ 2 / ħ ^ 2 := by positivity
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hk]
    apply mul_le_mul_of_nonneg_left _ hk
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
    have a0 := norm_nonneg (hopRun κ ħ c s 0)
    have an := norm_nonneg (hopRun κ ħ c s (Fin.last n))
    constructor <;> nlinarith

theorem place_mean_near {κ ħ η t : ℝ} (hħ : ħ ≠ 0) (ht : 0 ≤ t) (hη : 0 ≤ η) (c : Fin (n + 1))
    (hend : ∀ s ∈ Set.Icc (0 : ℝ) t, ‖hopRun κ ħ c s 0‖ ≤ η ∧ ‖hopRun κ ħ c s (Fin.last n)‖ ≤ η) :
    ‖ip (hopRun κ ħ c t) (placeL (hopRun κ ħ c t)) - (place c : ℂ)‖ ≤ 2 * κ ^ 2 / ħ ^ 2 * η * t * t := by
  have h := change_le (C := 2 * κ ^ 2 / ħ ^ 2 * η * t) ht
    (fun s => place_mean_moves hħ (hopRun κ ħ c) s (hopRun_moves κ ħ hħ c s)) (fun s hs => ?_)
  · rwa [place_mean_start] at h
  · have hs' : 0 ≤ s := hs.1
    have hsub : ∀ r ∈ Set.Icc (0 : ℝ) s, ‖hopRun κ ħ c r 0‖ ≤ η ∧ ‖hopRun κ ħ c r (Fin.last n)‖ ≤ η :=
      fun r hr => hend r ⟨hr.1, hr.2.trans hs.2⟩
    have := speed_mean_small hħ hs' c hsub
    have hk : 0 ≤ 2 * κ ^ 2 / ħ ^ 2 * η := by positivity
    exact this.trans (mul_le_mul_of_nonneg_left hs.2 hk)

end RecognitionPhysics.Derivation.Foundation.PostingSpread
