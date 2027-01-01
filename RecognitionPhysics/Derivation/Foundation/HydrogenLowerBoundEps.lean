import RecognitionPhysics.Derivation.Foundation.HydrogenFieldReg

namespace RecognitionPhysics.Derivation.Foundation.HydrogenLowerBoundEps

open MeasureTheory AtomicForms HydrogenFieldReg Metric

noncomputable section

variable {φ : Space 3 → ℝ}

theorem admissible_bounded (h : Admissible φ) : ∃ M, ∀ x, |φ x| ≤ M := by
  obtain ⟨⟨C, hC⟩, hs, _⟩ := h
  obtain ⟨M, hM⟩ := hC.continuous.bounded_above_of_compact_support hs
  exact ⟨M, fun x => by simpa [Real.norm_eq_abs] using hM x⟩

theorem admissible_integrable (h : Admissible φ) : Integrable φ :=
  h.1.choose_spec.continuous.integrable_of_hasCompactSupport h.2.1

theorem admissible_sq_integrable (h : Admissible φ) : Integrable fun x => φ x ^ 2 := by
  have hc : Continuous fun x => φ x ^ 2 := h.1.choose_spec.continuous.pow 2
  have hs : HasCompactSupport fun x => φ x ^ 2 := by
    have : (fun x => φ x ^ 2) = fun x => φ x * φ x := by funext x; ring
    rw [this]; exact h.2.1.mul_left
  exact hc.integrable_of_hasCompactSupport hs

theorem sq_lipschitz (h : Admissible φ) : ∃ D, LipschitzWith D fun x => φ x ^ 2 := by
  obtain ⟨C, hC⟩ := h.1
  obtain ⟨M, hM⟩ := admissible_bounded h
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 0)
  refine ⟨⟨2 * M * C, by positivity⟩, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  simp only [Real.dist_eq, NNReal.coe_mk]
  have hxy : |φ x - φ y| ≤ C * dist x y := by
    have := hC.dist_le_mul x y
    simpa [Real.dist_eq] using this
  have hsum : |φ x + φ y| ≤ 2 * M := by
    calc |φ x + φ y| ≤ |φ x| + |φ y| := abs_add_le _ _
      _ ≤ 2 * M := by linarith [hM x, hM y]
  calc |φ x ^ 2 - φ y ^ 2| = |φ x + φ y| * |φ x - φ y| := by
        rw [← abs_mul]; congr 1; ring
    _ ≤ 2 * M * (C * dist x y) := by
        apply mul_le_mul hsum hxy (abs_nonneg _) (by positivity)
    _ = 2 * M * C * dist x y := by ring

theorem lineDeriv_sq_eq_zero_off (x : Space 3) (hx : x ∉ tsupport φ) (v : Space 3) :
    lineDeriv ℝ (fun y => φ y ^ 2) x v = 0 := by
  have hnhds : (fun y => φ y ^ 2) =ᶠ[nhds x] fun _ => (0 : ℝ) := by
    have hopen : IsOpen (tsupport φ)ᶜ := (isClosed_tsupport φ).isOpen_compl
    filter_upwards [hopen.mem_nhds hx] with y hy
    rw [image_eq_zero_of_notMem_tsupport hy]
    ring
  rw [hnhds.lineDeriv_eq]
  simp [lineDeriv]

theorem lineDeriv_sq (x v : Space 3) (hd : LineDifferentiableAt ℝ φ x v) :
    lineDeriv ℝ (fun y => φ y ^ 2) x v = 2 * φ x * lineDeriv ℝ φ x v := by
  have hd' : HasDerivAt (fun t : ℝ => φ (x + t • v)) (lineDeriv ℝ φ x v) 0 :=
    hd.hasLineDerivAt
  have h2 := hd'.pow 2
  have h3 : HasDerivAt (fun t : ℝ => φ (x + t • v) ^ 2)
      (2 * φ x * lineDeriv ℝ φ x v) 0 := by
    convert h2 using 1
    simp
    try ring
  exact h3.deriv

theorem support_in_ball (h : Admissible φ) : ∃ R, 1 ≤ R ∧ tsupport φ ⊆ ball 0 R := by
  obtain ⟨R, hR⟩ := h.2.1.isCompact.isBounded.subset_ball 0
  exact ⟨max R 1, le_max_right _ _, hR.trans (ball_subset_ball (le_max_left _ _))⟩

theorem uReg_contDiff {ε : ℝ} (hε : ε ≠ 0) (i : Fin 3) : ContDiff ℝ ⊤ (uReg ε i) := by
  have hcoord : ContDiff ℝ ⊤ fun x : Space 3 => x i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hq : ContDiff ℝ ⊤ fun x : Space 3 => ‖x‖ ^ 2 + ε ^ 2 :=
    (contDiff_norm_sq ℝ).add contDiff_const
  have hne : ∀ x : Space 3, ‖x‖ ^ 2 + ε ^ 2 ≠ 0 := fun x => by
    have : 0 < ε ^ 2 := by positivity
    positivity
  have hsq : ContDiff ℝ ⊤ fun x : Space 3 => Real.sqrt (‖x‖ ^ 2 + ε ^ 2) := hq.sqrt hne
  exact hcoord.div hsq fun x => (sReg_pos hε x).ne'

theorem ibp_axis (h : Admissible φ) {ε : ℝ} (hε : ε ≠ 0) (i : Fin 3) :
    ∫ x, lineDeriv ℝ (uReg ε i) x (e i) * φ x ^ 2 =
      -∫ x, lineDeriv ℝ (fun y => φ y ^ 2) x (e i) * uReg ε i x := by
  obtain ⟨R, hR1, hR⟩ := support_in_ball h
  let χ : ContDiffBump (0 : Space 3) := ⟨R, R + 1, by linarith, by linarith⟩
  let v : Space 3 → ℝ := fun x => χ x * uReg ε i x
  have hv_smooth : ContDiff ℝ 1 v :=
    (χ.contDiff (n := 1)).mul ((uReg_contDiff hε i).of_le le_top)
  have hv_supp : HasCompactSupport v := χ.hasCompactSupport.mul_right
  obtain ⟨Cv, hCv⟩ := hv_smooth.lipschitzWith_of_hasCompactSupport hv_supp one_ne_zero
  obtain ⟨D, hD⟩ := sq_lipschitz h
  have hsq_supp : HasCompactSupport fun x => φ x ^ 2 := by
    have : (fun x => φ x ^ 2) = fun x => φ x * φ x := by funext x; ring
    rw [this]; exact h.2.1.mul_left
  have hibp := hCv.integral_lineDeriv_mul_eq (μ := volume) hD hsq_supp (e i)

  have hvu : ∀ x ∈ ball (0 : Space 3) R, v =ᶠ[nhds x] uReg ε i := by
    intro x hx
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    have : χ y = 1 := χ.one_of_mem_closedBall (ball_subset_closedBall hy)
    simp [v, this]
  have hL : ∀ x, lineDeriv ℝ v x (e i) * φ x ^ 2 = lineDeriv ℝ (uReg ε i) x (e i) * φ x ^ 2 := by
    intro x
    by_cases hx : x ∈ tsupport φ
    · rw [(hvu x (hR hx)).lineDeriv_eq]
    · rw [image_eq_zero_of_notMem_tsupport hx]
      ring
  have hRr : ∀ x, lineDeriv ℝ (fun y => φ y ^ 2) x (-e i) * v x =
      lineDeriv ℝ (fun y => φ y ^ 2) x (-e i) * uReg ε i x := by
    intro x
    by_cases hx : x ∈ tsupport φ
    · rw [(hvu x (hR hx)).self_of_nhds]
    · rw [lineDeriv_sq_eq_zero_off x hx]
      ring
  simp only [hL, hRr] at hibp
  rw [hibp, ← integral_neg]
  congr 1
  funext x
  rw [lineDeriv_neg]
  ring

end

end RecognitionPhysics.Derivation.Foundation.HydrogenLowerBoundEps
