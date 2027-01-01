import RecognitionPhysics.Derivation.Constants.AlphaGenesis.AlphaCorrectionCorrespondenceProbe
import RecognitionPhysics.Derivation.Constants.AlphaInputIntervals

namespace RecognitionPhysics.Derivation.Constants.LoopRateLaw

open AlphaGenesis AlphaGenesis.AlphaCorrectionCorrespondenceProbe AlphaGenesis.AlphaStatus
open AlphaInputIntervals

noncomputable section

def stiffness (r : ℝ) := bareStiffness + vacuumLoopStiffnessShift r

def kernel (b : ℝ) := b - 1 / 4 - 5 / (96 * b)

def approximate (p q r : ℝ) := 4 * q * kernel (5 * p + 3 + p * r ^ 2 / 18)

theorem stiffness_eq (r : ℝ) : stiffness r = 5 * phi + 3 + phi * r ^ 2 / 18 := by
  rw [stiffness, bareStiffness, phi_fifth_eq, vacuumLoopStiffnessShift]

theorem stiffness_large (r : ℝ) : 1 < stiffness r := by
  rw [stiffness_eq]
  linarith [one_lt_phi, mul_nonneg phi_pos.le (sq_nonneg r)]

theorem kernel_mono {a b : ℝ} (ha : 0 < a) (hab : a < b) : kernel a < kernel b := by
  have h : (5 : ℝ) / (96 * b) < 5 / (96 * a) :=
    div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith)
  unfold kernel
  linarith

theorem kernel_pos {b : ℝ} (hb : 1 < b) : 0 < kernel b :=
  lt_trans (by norm_num [kernel]) (kernel_mono (by norm_num) hb)

theorem loop_eq (r : ℝ) :
    loopDressedLatticeInverse r = 4 * Real.pi * kernel (stiffness r) := rfl

theorem loop_increasing {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    loopDressedLatticeInverse a < loopDressedLatticeInverse b := by
  have hr := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hab ha (by decide : 2 ≠ 0)) phi_pos
  have ht : stiffness a < stiffness b := by rw [stiffness_eq, stiffness_eq]; linarith
  rw [loop_eq, loop_eq]
  exact mul_lt_mul_of_pos_left (kernel_mono (by linarith [stiffness_large a]) ht) (by positivity)

theorem continuous_loop : Continuous loopDressedLatticeInverse := by
  have hp (r : ℝ) : 96 * (bareStiffness + vacuumLoopStiffnessShift r) ≠ 0 :=
    show 96 * stiffness r ≠ 0 by linarith [stiffness_large r]
  unfold loopDressedLatticeInverse twoLoopLatticeInverse
  have hv : Continuous vacuumLoopStiffnessShift := by unfold vacuumLoopStiffnessShift; fun_prop
  fun_prop (disch := intro r; exact hp r)

theorem unique_rate {x l u : ℝ} (hl : 0 ≤ l) (hlu : l < u)
    (hx : loopDressedLatticeInverse l < x) (hy : x < loopDressedLatticeInverse u) :
    ∃ r : ℝ, l < r ∧ r < u ∧ ∀ s : ℝ, 0 ≤ s → (loopDressedLatticeInverse s = x ↔ s = r) := by
  obtain ⟨r, ⟨hr, hs⟩, he⟩ :=
    intermediate_value_Icc hlu.le continuous_loop.continuousOn (show x ∈
      Set.Icc (loopDressedLatticeInverse l) (loopDressedLatticeInverse u) from ⟨hx.le, hy.le⟩)
  have h1 : l < r := lt_of_le_of_ne hr (by intro h; rw [h, he] at hx; exact lt_irrefl _ hx)
  have h2 : r < u := lt_of_le_of_ne hs (by intro h; rw [← h, he] at hy; exact lt_irrefl _ hy)
  refine ⟨r, h1, h2, ?_⟩
  intro s hs0
  constructor
  · intro h
    by_contra hne
    rcases lt_or_gt_of_ne hne with ht | ht
    · exact (loop_increasing hs0 ht).ne (h.trans he.symm)
    · exact (loop_increasing (hl.trans hr) ht).ne (he.trans h.symm)
  · rintro rfl
    exact he

theorem lower (r : ℝ) :
    approximate 1.6180339887498948 3.14159265358979323846 r < loopDressedLatticeInverse r := by
  have hs : 1 < 5 * 1.6180339887498948 + 3 + 1.6180339887498948 * r ^ 2 / 18 := by
    linarith [sq_nonneg r]
  have ht : 5 * 1.6180339887498948 + 3 + 1.6180339887498948 * r ^ 2 / 18 < stiffness r := by
    rw [stiffness_eq]
    linarith [PhiLadder.phi_bracket_tight.1,
      mul_le_mul_of_nonneg_right PhiLadder.phi_bracket_tight.1.le (sq_nonneg r)]
  rw [loop_eq, approximate]
  exact mul_lt_mul (by linarith [Real.pi_gt_d20]) (kernel_mono (by linarith) ht).le
    (kernel_pos hs) (by positivity)

theorem upper (r : ℝ) :
    loopDressedLatticeInverse r < approximate 1.6180339887498949 3.14159265358979323847 r := by
  have hs := stiffness_large r
  have ht : stiffness r < 5 * 1.6180339887498949 + 3 + 1.6180339887498949 * r ^ 2 / 18 := by
    rw [stiffness_eq]
    linarith [PhiLadder.phi_bracket_tight.2,
      mul_le_mul_of_nonneg_right PhiLadder.phi_bracket_tight.2.le (sq_nonneg r)]
  rw [loop_eq, approximate]
  exact mul_lt_mul (by linarith [Real.pi_lt_d20]) (kernel_mono (by linarith) ht).le
    (kernel_pos hs) (by norm_num)

theorem kinematic_interval :
    136.957126564084 < alphaInvKinematic ∧ alphaInvKinematic < 136.957126564086 := by
  obtain ⟨hl, hu⟩ := PhiLadder.phi_bracket_tight
  have h1 := mul_lt_mul Real.pi_gt_d20 hl.le (by norm_num) Real.pi_pos.le
  have h2 := mul_lt_mul Real.pi_lt_d20 hu.le phi_pos (by norm_num)
  rw [alphaInvKinematic, phi_fifth_eq]
  constructor <;> linarith [log_phi_interval.1, log_phi_interval.2, Real.pi_gt_d20, Real.pi_lt_d20]

theorem sharp_candidate_interval :
    137.03670403562 < alphaInvSharpCandidate ∧ alphaInvSharpCandidate < 137.03670403564 := by
  have hp : (0 : ℝ) < 4 * Real.pi := by positivity
  have h : 0.079577471545 < dynamicalResidue ∧ dynamicalResidue < 0.079577471547 := by
    rw [dynamicalResidue, lt_div_iff₀ hp, div_lt_iff₀ hp]
    constructor <;> linarith [Real.pi_gt_d20, Real.pi_lt_d20]
  rw [alphaInvSharpCandidate]
  constructor <;> linarith [kinematic_interval.1, kinematic_interval.2]

end

end RecognitionPhysics.Derivation.Constants.LoopRateLaw
