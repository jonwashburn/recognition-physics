import RecognitionPhysics.Physics.Gravity.TraceFreeTests

namespace RecognitionPhysics.Physics.Gravity.TraceFreeStationarity

noncomputable section

open scoped ContDiff Topology Matrix.Norms.Elementwise

open TraceFreeTests EinsteinFactor MeasureTheory

variable (g : SmoothMetric)

/-- The volume density has zero first variation at each point in every tested direction. -/
def Stationary : Prop :=
  ∀ h : CompactSmoothVariation, TraceFree g h → deriv (actionDiff g h) 0 = 0

theorem test_action (a b : Fin 4) (φ : Coord → ℝ) (hs : ContDiff ℝ ∞ φ)
    (hk : HasCompactSupport φ) :
    deriv (actionDiff g (testVariation g a b φ hs hk)) 0 =
      ∫ x : Coord, ((2 * ricci g x a b - 1 / 2 * ricciScalar g x * g.val x a b) *
        g.vol x) * φ x := by
  rw [(einstein_hilbert_first_variation g _).deriv]
  apply integral_congr_ae
  filter_upwards with x
  have ht : pair (einstein g x) (g.inv x) = -ricciScalar g x := by
    simp only [pair, mul_comm (einstein g x _ _), einstein_trace]
  change pair (einstein g x) (φ x • testMatrix g a b x) * g.vol x = _
  rw [pair_smul, pair_test, ht, einstein_symm g x b a]
  change φ x * ((ricci g x a b - 1 / 2 * ricciScalar g x * g.val x a b) +
    (ricci g x a b - 1 / 2 * ricciScalar g x * g.val x a b) - _) * g.vol x = _
  ring

theorem curvature_eq (h : Stationary g) :
    Proportional g (fun x => 1 / 4 * ricciScalar g x) := by
  intro x a b
  have hc : ContDiff ℝ ∞ (fun y => (2 * ricci g y a b -
      1 / 2 * ricciScalar g y * g.val y a b) * g.vol y) :=
    ((contDiff_const.mul (ricci_smooth g a b)).sub ((contDiff_const.mul (ricciScalar_smooth g)).mul
      (contDiff_matrix_apply g.smooth a b))).mul g.vol_smooth
  have he : (2 * ricci g x a b - 1 / 2 * ricciScalar g x * g.val x a b) * g.vol x = 0 := by
    refine eq_zero_of_integral_mul_eq_zero hc.continuous (fun φ hs hk => ?_) x
    rw [← test_action g a b φ hs hk]
    exact h _ (test_free g a b φ hs hk)
  linarith [(mul_eq_zero.mp he).resolve_right (g.vol_ne_zero x)]

def integratedTrace (h : CompactSmoothVariation) :=
  ∫ x : Coord, pair (g.val x) (h.val x) * g.vol x

theorem action_of_constant {c : ℝ} (hc : Proportional g (fun _ => c)) (h : CompactSmoothVariation) :
    deriv (actionDiff g h) 0 = -c * integratedTrace g h := by
  rw [(einstein_hilbert_first_variation g h).deriv, integratedTrace, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  simp only [einstein_eq g hc, pair, mul_assoc, ← Finset.mul_sum]

theorem stationary_iff :
    Stationary g ↔ ∃! c : ℝ, ∀ x i j, ricci g x i j = c * g.val x i j := by
  constructor
  · intro h
    exact EinsteinFactor.unique g (curvature_eq g h)
  · rintro ⟨c, hc, _⟩ h hh
    rw [action_of_constant g (c := c) hc, integratedTrace]
    simp [show ∀ x, pair (g.val x) (h.val x) = 0 from hh]

end

end RecognitionPhysics.Physics.Gravity.TraceFreeStationarity
