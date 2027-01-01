import RecognitionPhysics.Quantum.RecognitionFirst.LocalizedWeylRefinement
import Mathlib.Algebra.Order.Floor.Ring

noncomputable section

namespace RecognitionPhysics.Quantum.RecognitionFirst.LocalizedWeylRefinement

def stepFunction (δ : ℝ) (f : ℤ → ℂ) : ℝ → ℂ :=
  fun x => (Real.sqrt δ : ℂ)⁻¹ * f ⌊x / δ⌋

theorem stepFunction_blockRefine (δ : ℝ) (hδ : 0 < δ) (r : ℕ) [NeZero r]
    (f : ℤ → ℂ) : stepFunction (δ / r) (blockRefine r f) = stepFunction δ f := by
  have hr : (0 : ℝ) < r := by exact_mod_cast (NeZero.pos r)
  have hs : (Real.sqrt (r : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.2 hr)
  funext x
  dsimp [stepFunction, blockRefine, blockScale]
  have hx : x / (δ / (r : ℝ)) = (x / δ) * r := by rw [div_div_eq_mul_div]; ring
  rw [hx, Int.mul_natCast_floor_div_cancel (NeZero.ne r), Real.sqrt_div (le_of_lt hδ),
    Complex.ofReal_div, inv_div]
  field_simp

def weylMesh (N : ℕ) : ℝ := (Real.sqrt (N : ℝ))⁻¹

theorem weylMesh_pos (N : ℕ) [NeZero N] : 0 < weylMesh N := by
  unfold weylMesh
  exact inv_pos.mpr (Real.sqrt_pos.mpr (by exact_mod_cast (NeZero.pos N)))

theorem weylMesh_refine (N r : ℕ) [NeZero N] [NeZero r] :
    weylMesh (r * r * N) = weylMesh N / r := by
  unfold weylMesh
  rw [Nat.cast_mul, Nat.cast_mul, ← pow_two, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (Nat.cast_nonneg r)]
  ring

def finiteStep (N : ℕ) (f : ZMod N → ℂ) : ℝ → ℂ :=
  stepFunction (weylMesh N) (centerLift N f)

theorem finiteStep_refine (N r : ℕ) [NeZero N] [NeZero r] (f : ZMod N → ℂ) :
    finiteStep (r * r * N) (finiteRefine N r f) = finiteStep N f := by
  unfold finiteStep
  rw [centerLift_finiteRefine, weylMesh_refine,
    stepFunction_blockRefine _ (weylMesh_pos N)]

end RecognitionPhysics.Quantum.RecognitionFirst.LocalizedWeylRefinement
