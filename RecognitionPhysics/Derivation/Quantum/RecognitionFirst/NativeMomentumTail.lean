import RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativeMomentumBoundary

noncomputable section
namespace RecognitionPhysics.Quantum.RecognitionFirst.LocalizedWeylRefinement
open MeasureTheory Filter
open scoped Topology

theorem cellCoeff_congr_on (δ : ℝ) (q : ℤ) (f g : ContinuumH)
    (h : ∀ᵐ x ∂volume, x ∈ meshCell δ q → f x = g x) :
    cellCoeff δ q f = cellCoeff δ q g := by
  unfold cellCoeff
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [stepCell_ae δ q, h] with x he hx
  by_cases hmem : x ∈ meshCell δ q
  · rw [hx hmem]
  · rw [he, Set.indicator_of_notMem hmem]
    simp

theorem cellCoeff_weighted_bound
    (δ : ℝ) (hδ : 0 < δ) (q : ℤ) (c : ℝ) (hc : 0 < c) (f g : ContinuumH)
    (hg : ∀ᵐ x ∂volume, g x = (x : ℂ)^2 * f x)
    (hfar : ∀ x ∈ meshCell δ q, 1 ≤ c * x^2) :
    ‖cellCoeff δ q f‖ ≤ c * ‖g‖ := by
  let m : ℝ → ℂ := fun x => ((1 / max 1 (c * x^2) : ℝ) : ℂ)
  have hm : AEStronglyMeasurable m volume := by
    have hm' : Measurable m := by dsimp [m]; fun_prop
    exact hm'.aestronglyMeasurable
  have hb : ∀ᵐ x ∂volume, ‖m x‖ ≤ 1 := by
    apply Eventually.of_forall
    intro x
    have hd : 0 < max 1 (c * x^2) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    change ‖((1 / max 1 (c * x^2) : ℝ) : ℂ)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    apply (div_le_iff₀ hd).2
    simpa only [one_mul] using (le_max_left (1 : ℝ) (c * x^2))
  let H := phaseMultiplier m hm hb g
  let h : ContinuumH := (c : ℂ) • H
  have heq : cellCoeff δ q f = cellCoeff δ q h := by
    apply cellCoeff_congr_on
    filter_upwards [hg, phaseMultiplier_ae m hm hb g, Lp.coeFn_smul (c : ℂ) H]
      with x hx hM hs
    intro hmem
    have hcx : c * x^2 ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (hfar x hmem))
    have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
    have hxR : x ≠ 0 := by intro hz; simp [hz] at hcx
    have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hxR
    change f x = ((c : ℂ) • H) x
    rw [hs]
    simp only [Pi.smul_apply, smul_eq_mul]
    change f x = (c : ℂ) * H x
    rw [show H x = m x * g x from hM, hx]
    dsimp [m]
    rw [max_eq_right (hfar x hmem)]
    push_cast
    field_simp [hcC, hxC]
  rw [heq]
  calc
    ‖cellCoeff δ q h‖ ≤ ‖stepCell δ q‖ * ‖h‖ := norm_inner_le_norm _ _
    _ = ‖h‖ := by rw [(stepCell_orthonormal δ hδ).norm_eq_one q, one_mul]
    _ = c * ‖H‖ := by simp [h, norm_smul, Real.norm_eq_abs, abs_of_pos hc]
    _ ≤ c * ‖g‖ := mul_le_mul_of_nonneg_left (phaseMultiplier_norm_le m hm hb g) hc.le

def dyadicHalf (j : ℕ) : ℤ := 4 * (2 : ℤ)^j * (2 : ℤ)^j

theorem dyadicSize_twice_half (j : ℕ) : (dyadicSize j : ℤ) = 2 * dyadicHalf j := by
  unfold dyadicSize dyadicHalf
  push_cast
  ring

theorem dyadicHalf_ge_four (j : ℕ) : 4 ≤ dyadicHalf j := by
  have hp : 1 ≤ (2 : ℤ)^j := one_le_pow₀ (by norm_num)
  unfold dyadicHalf
  nlinarith

theorem dyadic_mesh_half (j : ℕ) :
    (weylMesh (dyadicSize j))^2 * (2 * (dyadicHalf j : ℝ)) = 1 := by
  have he : (dyadicSize j : ℝ) = 2 * (dyadicHalf j : ℝ) := by
    exact_mod_cast dyadicSize_twice_half j
  rw [← he, weylMesh_sq]
  exact inv_mul_cancel₀ (by exact_mod_cast (NeZero.ne (dyadicSize j)))

theorem dyadic_edge_cell_far (j : ℕ) (q : ℤ)
    (hq : q = -dyadicHalf j - 1 ∨ q = -dyadicHalf j ∨
      q = dyadicHalf j - 1 ∨ q = dyadicHalf j) :
    ∀ x ∈ meshCell (weylMesh (dyadicSize j)) q,
      1 ≤ 16 * (weylMesh (dyadicSize j))^2 * x^2 := by
  intro x hx
  let δ := weylMesh (dyadicSize j)
  let b : ℝ := dyadicHalf j
  have hδ : 0 < δ := weylMesh_pos _
  have hb : 4 ≤ b := by dsimp [b]; exact_mod_cast dyadicHalf_ge_four j
  have hm : δ^2 * (2 * b) = 1 := dyadic_mesh_half j
  have hsmall : δ^2 ≤ 1 / 8 := by nlinarith [mul_nonneg (sq_nonneg δ) (sub_nonneg.mpr hb)]
  have hr : 1 ≤ 4 * δ * ((b - 1) * δ) := by nlinarith
  have hedges : x ≤ -((b - 1) * δ) ∨ (b - 1) * δ ≤ x := by
    simp only [meshCell, Set.mem_Ico] at hx
    rcases hq with rfl | rfl | rfl | rfl
    · left; push_cast at hx; change _ ≤ x ∧ x < _ at hx; dsimp [b, δ] at *; nlinarith [hx.2]
    · left; push_cast at hx; dsimp [b, δ] at *; nlinarith [hx.2]
    · right; push_cast at hx; dsimp [b, δ] at *; nlinarith [hx.1]
    · right; dsimp [b, δ] at *; nlinarith [hx.1]
  change 1 ≤ 16 * δ^2 * x^2
  rcases hedges with hl | hu
  · have ht := mul_le_mul_of_nonneg_left hl (show 0 ≤ 4 * δ by positivity)
    have he : 4 * δ * x ≤ -1 := by nlinarith
    nlinarith [sq_nonneg (4 * δ * x + 1)]
  · have ht := mul_le_mul_of_nonneg_left hu (show 0 ≤ 4 * δ by positivity)
    have he : 1 ≤ 4 * δ * x := by nlinarith
    nlinarith [sq_nonneg (4 * δ * x - 1)]

theorem dyadic_edge_coeff_bound (j : ℕ) (q : ℤ)
    (hq : q = -dyadicHalf j - 1 ∨ q = -dyadicHalf j ∨
      q = dyadicHalf j - 1 ∨ q = dyadicHalf j)
    (f g : ContinuumH) (hg : ∀ᵐ x ∂volume, g x = (x : ℂ)^2 * f x) :
    ‖cellCoeff (weylMesh (dyadicSize j)) q f‖ ≤
      (16 * (weylMesh (dyadicSize j))^2) * ‖g‖ :=
  cellCoeff_weighted_bound _ (weylMesh_pos _) q _ (by have := weylMesh_pos (dyadicSize j); positivity)
    f g hg (dyadic_edge_cell_far j q hq)

end RecognitionPhysics.Quantum.RecognitionFirst.LocalizedWeylRefinement
