import RecognitionPhysics.Derivation.Foundation.HydrogenLowerBound

namespace RecognitionPhysics.Derivation.Foundation.HydrogenTrial

open MeasureTheory AtomicForms HydrogenFieldReg Metric Filter Topology Set

noncomputable section

def trial (R : ℝ) (x : Space 3) : ℝ := max 0 (Real.exp (-‖x‖) - Real.exp (-R))

theorem exp_neg_lipschitz_aux {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    Real.exp (-s) - Real.exp (-t) ≤ t - s := by
  have h1 : Real.exp (-t) = Real.exp (-s) * Real.exp (-(t - s)) := by
    rw [← Real.exp_add]; ring_nf
  have h2 : 1 - (t - s) ≤ Real.exp (-(t - s)) := by
    have := Real.add_one_le_exp (-(t - s)); linarith
  have h3 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hE : Real.exp (-(t - s)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hA : 0 ≤ 1 - Real.exp (-(t - s)) := by linarith
  have hB : Real.exp (-s) * (1 - Real.exp (-(t - s))) ≤ 1 - Real.exp (-(t - s)) := by
    nlinarith
  rw [h1]
  calc Real.exp (-s) - Real.exp (-s) * Real.exp (-(t - s))
      = Real.exp (-s) * (1 - Real.exp (-(t - s))) := by ring
    _ ≤ 1 - Real.exp (-(t - s)) := hB
    _ ≤ t - s := by linarith

theorem exp_neg_abs_sub {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    |Real.exp (-s) - Real.exp (-t)| ≤ |s - t| := by
  rcases le_total s t with hst | hts
  · have h := exp_neg_lipschitz_aux hs hst
    have hmono : Real.exp (-t) ≤ Real.exp (-s) := Real.exp_le_exp.mpr (by linarith)
    rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · have h := exp_neg_lipschitz_aux ht hts
    have hmono : Real.exp (-s) ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by linarith)
    rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
    linarith

theorem trial_lipschitz (R : ℝ) : LipschitzWith 1 (trial R) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [trial, Real.dist_eq, NNReal.coe_one, one_mul]
  calc |max 0 (Real.exp (-‖x‖) - Real.exp (-R)) - max 0 (Real.exp (-‖y‖) - Real.exp (-R))|
      = |max (Real.exp (-‖x‖) - Real.exp (-R)) 0 - max (Real.exp (-‖y‖) - Real.exp (-R)) 0| := by
        rw [max_comm 0, max_comm 0]
    _ ≤ |(Real.exp (-‖x‖) - Real.exp (-R)) - (Real.exp (-‖y‖) - Real.exp (-R))| :=
        abs_max_sub_max_le_abs _ _ _
    _ = |Real.exp (-‖x‖) - Real.exp (-‖y‖)| := by ring_nf
    _ ≤ |‖x‖ - ‖y‖| := exp_neg_abs_sub (norm_nonneg x) (norm_nonneg y)
    _ ≤ ‖x - y‖ := abs_norm_sub_norm_le x y
    _ = dist x y := (dist_eq_norm x y).symm

theorem trial_zero_of_ge {R : ℝ} {x : Space 3} (hx : R ≤ ‖x‖) : trial R x = 0 := by
  unfold trial
  apply max_eq_left
  have : Real.exp (-‖x‖) ≤ Real.exp (-R) := Real.exp_le_exp.mpr (by linarith)
  linarith

theorem trial_admissible {R : ℝ} (hR : 0 < R) : Admissible (trial R) := by
  refine ⟨⟨1, trial_lipschitz R⟩, ?_, ⟨0, ?_⟩⟩
  · apply HasCompactSupport.intro (isCompact_closedBall (0 : Space 3) R)
    intro x hx
    simp only [mem_closedBall, dist_zero_right, not_le] at hx
    exact trial_zero_of_ge hx.le
  · have h : Real.exp (-R) < 1 := by
      have := Real.exp_lt_exp.mpr (show -R < 0 by linarith)
      rwa [Real.exp_zero] at this
    unfold trial
    rw [norm_zero, neg_zero, Real.exp_zero, max_eq_right (by linarith)]
    linarith

def inner (R : ℝ) (x : Space 3) : ℝ := Real.exp (-‖x‖) - Real.exp (-R)

theorem trial_eq_inner_near {R : ℝ} {x : Space 3} (hx : ‖x‖ < R) :
    trial R =ᶠ[𝓝 x] inner R := by
  have hopen : IsOpen {y : Space 3 | ‖y‖ < R} := isOpen_lt continuous_norm continuous_const
  filter_upwards [hopen.mem_nhds hx] with y hy
  unfold trial inner
  apply max_eq_right
  have hy' : ‖y‖ < R := hy
  have : Real.exp (-R) < Real.exp (-‖y‖) := Real.exp_lt_exp.mpr (by linarith)
  linarith

theorem trial_eq_zero_near {R : ℝ} {x : Space 3} (hx : R < ‖x‖) :
    trial R =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
  have hopen : IsOpen {y : Space 3 | R < ‖y‖} := isOpen_lt continuous_const continuous_norm
  filter_upwards [hopen.mem_nhds hx] with y hy
  exact trial_zero_of_ge (le_of_lt hy)

theorem inner_line_hasDerivAt (R : ℝ) {x : Space 3} (hx : x ≠ 0) (i : Fin 3) :
    HasDerivAt (fun t : ℝ => inner R (x + t • e i))
      (Real.exp (-‖x‖) * (-(x i / ‖x‖))) 0 := by
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hfun : (fun t : ℝ => inner R (x + t • e i)) =
      fun t : ℝ => Real.exp (-Real.sqrt (‖x‖ ^ 2 + 2 * t * x i + t ^ 2)) - Real.exp (-R) := by
    funext t
    simp only [inner]
    rw [← norm_add_line_sq, Real.sqrt_sq (norm_nonneg _)]
  have hq0 : ‖x‖ ^ 2 + 2 * 0 * x i + 0 ^ 2 ≠ 0 := by
    simp only [mul_zero, zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow]
    positivity
  have hpoly : HasDerivAt (fun t : ℝ => ‖x‖ ^ 2 + 2 * t * x i + t ^ 2) (2 * x i) 0 := by
    have h1 := ((hasDerivAt_id' (0 : ℝ)).const_mul (2 : ℝ)).mul_const (x i)
    have h2 := hasDerivAt_pow 2 (0 : ℝ)
    have h3 := (h1.const_add (‖x‖ ^ 2)).add h2
    convert h3 using 1
    simp
  have hsq := hpoly.sqrt hq0
  have hs0 : Real.sqrt (‖x‖ ^ 2 + 2 * 0 * x i + 0 ^ 2) = ‖x‖ := by
    simp [Real.sqrt_sq (norm_nonneg x)]
  have hneg := hsq.neg
  simp only [Pi.neg_def] at hneg
  have hexp := (hneg.exp).sub_const (Real.exp (-R))
  have key : HasDerivAt
      (fun t : ℝ => Real.exp (-Real.sqrt (‖x‖ ^ 2 + 2 * t * x i + t ^ 2)) - Real.exp (-R))
      (Real.exp (-‖x‖) * (-(x i / ‖x‖))) 0 := by
    convert hexp using 1
    rw [hs0]
    field_simp
    try ring
  exact key.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => congrFun hfun t)

theorem inner_differentiableAt (R : ℝ) {x : Space 3} (hx : x ≠ 0) :
    DifferentiableAt ℝ (inner R) x := by
  unfold inner
  exact ((differentiableAt_id.norm ℝ hx).neg.exp).sub_const _

theorem kinetic_trial_inside {R : ℝ} {x : Space 3} (hx0 : x ≠ 0) (hxR : ‖x‖ < R) :
    kineticDensity (trial R) x = Real.exp (-2 * ‖x‖) := by
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hfd : fderiv ℝ (trial R) x = fderiv ℝ (inner R) x := (trial_eq_inner_near hxR).fderiv_eq
  have hcomp : ∀ i, fderiv ℝ (trial R) x (e i) = Real.exp (-‖x‖) * (-(x i / ‖x‖)) := by
    intro i
    rw [hfd, ← (inner_differentiableAt R hx0).lineDeriv_eq_fderiv]
    exact (inner_line_hasDerivAt R hx0 i).deriv
  simp only [kineticDensity]
  have he : ∀ i : Fin 3, EuclideanSpace.single i (1 : ℝ) = e i := fun i => rfl
  simp only [he, hcomp]
  have hsum : ∑ i : Fin 3, (Real.exp (-‖x‖) * (-(x i / ‖x‖))) ^ 2 =
      Real.exp (-‖x‖) ^ 2 * ((∑ i : Fin 3, x i ^ 2) / ‖x‖ ^ 2) := by
    rw [Finset.sum_div, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by field_simp
  rw [hsum, ← norm_sq_eq_sum, div_self (by positivity), mul_one, ← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem kinetic_trial_outside {R : ℝ} {x : Space 3} (hxR : R < ‖x‖) :
    kineticDensity (trial R) x = 0 := by
  have hfd : fderiv ℝ (trial R) x = fderiv ℝ (fun _ : Space 3 => (0 : ℝ)) x :=
    (trial_eq_zero_near hxR).fderiv_eq
  simp only [kineticDensity, hfd]
  simp

end

end RecognitionPhysics.Derivation.Foundation.HydrogenTrial
