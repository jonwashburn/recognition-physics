import RecognitionPhysics.Quantum.RecognitionFirst.LocalizedWeylRefinement
import RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativeFiniteWeyl
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

noncomputable section

namespace RecognitionPhysics.Quantum.RecognitionFirst.LocalizedWeylRefinement

open scoped BigOperators
open RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativeFiniteWeyl

theorem character_refine_scale (N r : ℕ) [NeZero N] [NeZero r] (j : ℤ) :
    ZMod.stdAddChar ((r * r * j : ℤ) : ZMod (r * r * N)) =
      ZMod.stdAddChar (j : ZMod N) := by
  rw [ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  have hr : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
  have hn : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  field_simp

theorem character_refine_decompose (N r : ℕ) [NeZero N] [NeZero r] (n z : ℤ) :
    ZMod.stdAddChar (((r : ℤ) * n * z : ℤ) : ZMod (r * r * N)) =
      ZMod.stdAddChar (((r : ℤ) * n * (z % (r : ℤ)) : ℤ) : ZMod (r * r * N)) *
        ZMod.stdAddChar ((n * (z / (r : ℤ)) : ℤ) : ZMod N) := by
  have hz := Int.mul_ediv_add_emod z (r : ℤ)
  have heq : (r : ℤ) * n * z =
      (r : ℤ) * n * (z % (r : ℤ)) + (r : ℤ) * r * (n * (z / (r : ℤ))) := by
    calc
      (r : ℤ) * n * z = (r : ℤ) * n * ((r : ℤ) * (z / (r : ℤ)) + z % (r : ℤ)) := by rw [hz]
      _ = _ := by ring
  rw [heq, Int.cast_add, AddChar.map_add_eq_mul, character_refine_scale]

theorem finiteRefine_clock (N r : ℕ) [NeZero N] [NeZero r] (n : ℤ)
    (f : ZMod N → ℂ) (k : ZMod (r * r * N)) :
    clockBy (((r : ℤ) * n : ℤ) : ZMod (r * r * N)) (finiteRefine N r f) k =
      ZMod.stdAddChar (((r : ℤ) * n * (centerRep k % (r : ℤ)) : ℤ) : ZMod (r * r * N)) *
        finiteRefine N r (clockBy (n : ZMod N) f) k := by
  change ZMod.stdAddChar _ * (blockScale r * centerLift N f (centerRep k / (r : ℤ))) =
    _ * (blockScale r * centerLift N (clockBy (n : ZMod N) f) (centerRep k / (r : ℤ)))
  have hc : (((r : ℤ) * n : ℤ) : ZMod (r * r * N)) * k =
      (((r : ℤ) * n * centerRep k : ℤ) : ZMod (r * r * N)) := by
    simp only [Int.cast_mul, cast_centerRep]
  rw [hc, character_refine_decompose]
  dsimp [centerLift]
  split_ifs with hk
  · simp only [clockBy, ← Int.cast_mul]
    ring
  · ring

theorem finiteRefine_clock_residual (N r : ℕ) [NeZero N] [NeZero r] (n : ℤ)
    (f : ZMod N → ℂ) (k : ZMod (r * r * N)) :
    clockBy (((r : ℤ) * n : ℤ) : ZMod (r * r * N)) (finiteRefine N r f) k -
        finiteRefine N r (clockBy (n : ZMod N) f) k =
      (ZMod.stdAddChar (((r : ℤ) * n * (centerRep k % (r : ℤ)) : ℤ) :
        ZMod (r * r * N)) - 1) * finiteRefine N r (clockBy (n : ZMod N) f) k := by
  rw [finiteRefine_clock]
  ring

theorem character_refine_phase (N r : ℕ) [NeZero N] [NeZero r] (n t : ℤ) :
    ZMod.stdAddChar (((r : ℤ) * n * t : ℤ) : ZMod (r * r * N)) =
      Complex.exp (Complex.I * ((2 * Real.pi * (n : ℝ) * t / ((r : ℝ) * N) : ℝ) : ℂ)) := by
  rw [ZMod.stdAddChar_coe]
  congr 1
  push_cast
  have hr : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
  have hn : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  field_simp

theorem character_refine_phase_bound (N r : ℕ) [NeZero N] [NeZero r] (n t : ℤ)
    (ht0 : 0 ≤ t) (htr : t ≤ (r : ℤ)) :
    ‖ZMod.stdAddChar (((r : ℤ) * n * t : ℤ) : ZMod (r * r * N)) - 1‖ ≤
      2 * Real.pi * |(n : ℝ)| / N := by
  have hr : (0 : ℝ) < r := by exact_mod_cast (NeZero.pos r)
  have hn : (0 : ℝ) < N := by exact_mod_cast (NeZero.pos N)
  have ht : (0 : ℝ) ≤ t := by exact_mod_cast ht0
  have htle : (t : ℝ) ≤ r := by exact_mod_cast htr
  rw [character_refine_phase]
  calc
    _ ≤ ‖(2 * Real.pi * (n : ℝ) * t / ((r : ℝ) * N) : ℝ)‖ :=
      Real.norm_exp_I_mul_ofReal_sub_one_le
    _ = (2 * Real.pi * |(n : ℝ)| / N) * ((t : ℝ) / r) := by
      rw [Real.norm_eq_abs]
      simp only [abs_div, abs_mul, abs_of_nonneg ht, abs_of_pos hr,
        abs_of_pos hn, abs_of_pos Real.pi_pos, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      ring
    _ ≤ (2 * Real.pi * |(n : ℝ)| / N) * 1 := by
      apply mul_le_mul_of_nonneg_left ((div_le_one hr).2 htle)
      positivity
    _ = _ := mul_one _

theorem finiteRefine_clock_norm_bound (N r : ℕ) [NeZero N] [NeZero r] (n : ℤ)
    (f : ZMod N → ℂ) (k : ZMod (r * r * N)) :
    ‖clockBy (((r : ℤ) * n : ℤ) : ZMod (r * r * N)) (finiteRefine N r f) k -
      finiteRefine N r (clockBy (n : ZMod N) f) k‖ ≤
      (2 * Real.pi * |(n : ℝ)| / N) * ‖finiteRefine N r (clockBy (n : ZMod N) f) k‖ := by
  rw [finiteRefine_clock_residual, norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply character_refine_phase_bound
  · exact Int.emod_nonneg _ (by exact_mod_cast (NeZero.ne r))
  · exact le_of_lt (Int.emod_lt_of_pos _ (by exact_mod_cast (NeZero.pos r)))

theorem clock_squaredNorm (N : ℕ) [NeZero N] (n : ZMod N) (f : ZMod N → ℂ) :
    (∑ k : ZMod N, Complex.normSq (clockBy n f k)) = ∑ k : ZMod N, Complex.normSq (f k) := by
  simp only [clockBy, Complex.normSq_mul, ZMod.stdAddChar_apply, Circle.normSq_coe, one_mul]

theorem finiteRefine_clock_squaredNorm_bound (N r : ℕ) [NeZero N] [NeZero r] (n : ℤ)
    (f : ZMod N → ℂ) :
    (∑ k : ZMod (r * r * N), Complex.normSq
      (clockBy (((r : ℤ) * n : ℤ) : ZMod (r * r * N)) (finiteRefine N r f) k -
        finiteRefine N r (clockBy (n : ZMod N) f) k)) ≤
      (2 * Real.pi * |(n : ℝ)| / N)^2 * ∑ k : ZMod N, Complex.normSq (f k) := by
  calc
    _ ≤ ∑ k : ZMod (r * r * N),
        (2 * Real.pi * |(n : ℝ)| / N)^2 *
          Complex.normSq (finiteRefine N r (clockBy (n : ZMod N) f) k) := by
      apply Finset.sum_le_sum
      intro k _
      simpa only [mul_pow, ← Complex.normSq_eq_norm_sq] using
        pow_le_pow_left₀ (norm_nonneg _) (finiteRefine_clock_norm_bound N r n f k) 2
    _ = _ := by rw [← Finset.mul_sum, finiteRefine_isometry, clock_squaredNorm]

end RecognitionPhysics.Quantum.RecognitionFirst.LocalizedWeylRefinement
