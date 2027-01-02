import RecognitionPhysics.Derivation.Astrophysics.LuminosityBounds
import RecognitionPhysics.Derivation.Constants

/-!
# Reading luminosity discrepancies in the public comparison cost

The arguments of score are positive densities or luminosities in
the same units. The curve is a hypothesis independent of this score.
-/

noncomputable section

namespace RecognitionPhysics.Derivation.Astrophysics.LuminosityComparison

open Real Constants Cost LuminosityProfile LuminosityBounds

def score (x y : ℝ) := Jcost (x / y)

theorem matched {x : ℝ} (hx : x ≠ 0) : score x x = 0 := by
  rw [score, div_self hx, Jcost_unit0]

theorem nonneg {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 ≤ score x y :=
  Jcost_nonneg (div_pos hx hy)

theorem symmetric {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    score x y = score y x := by
  rw [score, score, Jcost_symm (div_pos hx hy), inv_div]

theorem strict {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : x ≠ y) :
    0 < score x y := by
  have hp := div_pos hx hy
  have hd : x / y - 1 ≠ 0 := sub_ne_zero.mpr (mt (div_eq_one_iff_eq hy.ne.symm).mp h)
  rw [score, Jcost_eq_sq hp.ne.symm]
  exact div_pos (sq_pos_of_ne_zero hd) (by positivity)

theorem golden {y : ℝ} (hy : 0 < y) :
    score (y * phi) y = phi - 3 / 2 ∧
    0.11 < score (y * phi) y ∧ score (y * phi) y < 0.12 := by
  have hi : phi⁻¹ = phi - 1 := by
    apply mul_left_cancel₀ phi_ne_zero
    rw [mul_inv_cancel₀ phi_ne_zero]
    linarith [phi_sq_eq]
  rw [score, mul_div_cancel_left₀ _ hy.ne.symm, Jcost, hi]
  constructor
  · ring
  · constructor <;> linarith [phi_gt_onePointSixOne, phi_lt_onePointSixTwo]

/-- Every nonnegative cost tolerance corresponds to a closed log radius. -/
def radius (c : ℝ) := log (1 + c + sqrt (c * (c + 2)))

theorem radius_nonneg {c : ℝ} (hc : 0 ≤ c) : 0 ≤ radius c := by
  apply Real.log_nonneg
  linarith [Real.sqrt_nonneg (c * (c + 2))]

theorem radius_exact {c : ℝ} (hc : 0 ≤ c) : Jcost (exp (radius c)) = c := by
  have hp : 0 < 1 + c + sqrt (c * (c + 2)) := by positivity
  rw [radius, Real.exp_log hp, Jcost]
  have hi : (1 + c + sqrt (c * (c + 2)))⁻¹ = 1 + c - sqrt (c * (c + 2)) := by
    apply mul_left_cancel₀ hp.ne.symm
    rw [mul_inv_cancel₀ hp.ne.symm]
    linarith [Real.sq_sqrt (show 0 ≤ c * (c + 2) by positivity)]
  rw [hi]
  ring

theorem score_iff (x y : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    score (exp x) (exp y) ≤ c ↔ |x - y| ≤ radius c := by
  calc
    _ ↔ Jcost (exp (x - y)) ≤ Jcost (exp (radius c)) := by
      rw [radius_exact hc, Real.exp_sub, score]
    _ ↔ _ := by
      rw [Jcost_exp_cosh, Jcost_exp_cosh, sub_le_sub_iff_right, Real.cosh_le_cosh,
        abs_of_nonneg (radius_nonneg hc)]

def radii (c : ℝ × ℝ × ℝ) := (radius c.1, radius c.2.1, radius c.2.2)

theorem valid_radii {c : ℝ × ℝ × ℝ} (hc : valid c) : valid (radii c) :=
  ⟨radius_nonneg hc.1, radius_nonneg hc.2.1, radius_nonneg hc.2.2⟩

/-- q contains arbitrary log densities. c gives three cost tolerances. -/
def passes (u v : ℝ) (q c p : ℝ × ℝ × ℝ) : Prop :=
  score (density p 1) (exp q.1) ≤ c.1 ∧
  score (density p u) (exp q.2.1) ≤ c.2.1 ∧
  score (density p v) (exp q.2.2) ≤ c.2.2

theorem passes_iff (u v : ℝ) (q p : ℝ × ℝ × ℝ) {c : ℝ × ℝ × ℝ} (hc : valid c) :
    passes u v q c p ↔ within (sample u v p) q (radii c) := by
  rw [passes, reference, density, density, score_iff _ _ hc.1,
    score_iff _ _ hc.2.1, score_iff _ _ hc.2.2]
  rfl

theorem fixed_iff {u v : ℝ} (hu : 1 < u) (hv : u < v)
    (q : ℝ × ℝ × ℝ) {c : ℝ × ℝ × ℝ} (hc : valid c) (b : ℝ) :
    (∃ p : ℝ × ℝ × ℝ, p.2.2 = b ∧ passes u v q c p) ↔
      |det u v * b - bend u v q| ≤ width u v (radii c) := by
  simp_rw [passes_iff u v q _ hc]
  exact range_iff hu hv q (valid_radii hc) b

theorem positive_iff {u v : ℝ} (hu : 1 < u) (hv : u < v)
    (q : ℝ × ℝ × ℝ) {c : ℝ × ℝ × ℝ} (hc : valid c) :
    (∃ p : ℝ × ℝ × ℝ, 0 < p.2.2 ∧ passes u v q c p) ↔
    0 < bend u v q + width u v (radii c) := by
  simp_rw [passes_iff u v q _ hc]
  exact possible_iff hu hv q (valid_radii hc)

theorem common_iff {u v : ℝ} (hu : 1 < u) (hv : u < v)
    (q : ℝ × ℝ × ℝ) {c : ℝ} (hc : 0 ≤ c) :
    (∃ p : ℝ × ℝ × ℝ, 0 < p.2.2 ∧ passes u v q (c,c,c) p) ↔
    0 < bend u v q + 2 * log v * radius c := by
  rw [positive_iff hu hv q (show valid (c,c,c) from ⟨hc,hc,hc⟩), radii, equal_width]

end RecognitionPhysics.Derivation.Astrophysics.LuminosityComparison

end
