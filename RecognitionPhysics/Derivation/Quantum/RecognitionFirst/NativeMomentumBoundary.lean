import RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativeMomentumCells

noncomputable section
namespace RecognitionPhysics.Quantum.RecognitionFirst.LocalizedWeylRefinement
open MeasureTheory Filter RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativeFiniteWeyl
open scoped Topology

theorem centerRep_succ_even (N : ℕ) [NeZero N] (H : ℤ)
    (hN : (N : ℤ) = 2 * H) (k : ZMod N) :
    centerRep (k + 1) = if centerRep k = H - 1 then -H else centerRep k + 1 := by
  have hb := centerRep_bounds k
  have hpos : (0 : ℤ) < N := by exact_mod_cast NeZero.pos N
  have hcast : ((2 * H : ℤ) : ZMod N) = 0 := by rw [← hN]; simp
  by_cases hk : centerRep k = H - 1
  · rw [if_pos hk]
    have hc : ((-H : ℤ) : ZMod N) = k + 1 := by
      rw [← cast_centerRep k, hk]
      push_cast at hcast ⊢
      linear_combination -hcast
    rw [← hc]
    apply centerRep_intCast
    omega
  · rw [if_neg hk]
    have hc : ((centerRep k + 1 : ℤ) : ZMod N) = k + 1 := by
      simp only [Int.cast_add, Int.cast_one, cast_centerRep]
    rw [← hc]
    apply centerRep_intCast
    omega

theorem centerRep_pred_even (N : ℕ) [NeZero N] (H : ℤ)
    (hN : (N : ℤ) = 2 * H) (k : ZMod N) :
    centerRep (k - 1) = if centerRep k = -H then H - 1 else centerRep k - 1 := by
  have hb := centerRep_bounds k
  have hpos : (0 : ℤ) < N := by exact_mod_cast NeZero.pos N
  have hcast : ((2 * H : ℤ) : ZMod N) = 0 := by rw [← hN]; simp
  by_cases hk : centerRep k = -H
  · rw [if_pos hk]
    have hc : ((H - 1 : ℤ) : ZMod N) = k - 1 := by
      rw [← cast_centerRep k, hk]
      push_cast at hcast ⊢
      linear_combination hcast
    rw [← hc]
    apply centerRep_intCast
    omega
  · rw [if_neg hk]
    have hc : ((centerRep k - 1 : ℤ) : ZMod N) = k - 1 := by
      simp only [Int.cast_sub, Int.cast_one, cast_centerRep]
    rw [← hc]
    apply centerRep_intCast
    omega

def finiteCentralDifference (N : ℕ) [NeZero N] (c : EuclideanSpace ℂ (ZMod N)) :
    EuclideanSpace ℂ (ZMod N) :=
  (((2 * weylMesh N)⁻¹ : ℝ) : ℂ) •
    (finiteShiftLinear N (-1) c - finiteShiftLinear N 1 c)

def cellBoundaryCoefficients (N : ℕ) [NeZero N] (H : ℤ) (f : ContinuumH) :
    EuclideanSpace ℂ (ZMod N) :=
  EuclideanSpace.single (-H : ZMod N)
      (cellCoeff (weylMesh N) (-H - 1) f - cellCoeff (weylMesh N) (H - 1) f) +
    EuclideanSpace.single ((H - 1 : ℤ) : ZMod N)
      (cellCoeff (weylMesh N) (-H) f - cellCoeff (weylMesh N) H f)

theorem centerRep_eq_iff_even (N : ℕ) [NeZero N] (H q : ℤ)
    (hN : (N : ℤ) = 2 * H) (hq : -H ≤ q ∧ q < H) (k : ZMod N) :
    centerRep k = q ↔ k = (q : ZMod N) := by
  constructor
  · intro hk
    rw [← hk, cast_centerRep]
  · rintro rfl
    apply centerRep_intCast
    omega

theorem finiteCentralDifference_adjoint (N : ℕ) [NeZero N] (H : ℤ)
    (hN : (N : ℤ) = 2 * H) (f : ContinuumH) :
    finiteCentralDifference N ((finiteInclusion N).adjoint f) =
      (finiteInclusion N).adjoint (centralDifference (weylMesh N) f) +
        (((2 * weylMesh N)⁻¹ : ℝ) : ℂ) • cellBoundaryCoefficients N H f := by
  have hpos : (0 : ℤ) < N := by exact_mod_cast NeZero.pos N
  ext k
  simp only [finiteCentralDifference, PiLp.smul_apply, PiLp.sub_apply,
    PiLp.add_apply, finiteShiftLinear, LinearMap.coe_mk, AddHom.coe_mk,
    shiftBy, sub_neg_eq_add, finiteInclusion_adjoint_coeff,
    smul_eq_mul, cellCoeff_centralDifference]
  rw [centerRep_succ_even N H hN, centerRep_pred_even N H hN]
  have hlo : (centerRep k = -H) ↔ k = (-H : ZMod N) := by
    simpa only [Int.cast_neg] using centerRep_eq_iff_even N H (-H) hN (by omega) k
  have hhi : (centerRep k = H - 1) ↔ k = ((H - 1 : ℤ) : ZMod N) :=
    centerRep_eq_iff_even N H (H - 1) hN (by omega) k
  have hboundary : cellBoundaryCoefficients N H f k =
      (if centerRep k = -H then
        cellCoeff (weylMesh N) (-H - 1) f - cellCoeff (weylMesh N) (H - 1) f else 0) +
      (if centerRep k = H - 1 then
        cellCoeff (weylMesh N) (-H) f - cellCoeff (weylMesh N) H f else 0) := by
    simp only [cellBoundaryCoefficients, PiLp.add_apply, EuclideanSpace.single_apply]
    simp only [← hlo, ← hhi]
  rw [hboundary]
  by_cases hl : centerRep k = -H <;> by_cases hu : centerRep k = H - 1
  · omega
  · simp only [if_pos hl, if_neg hu, add_zero]
    rw [hl]
    ring
  · simp only [if_neg hl, if_pos hu, zero_add]
    rw [hu]
    have he : H - 1 + 1 = H := by omega
    rw [he]
    ring
  · simp only [if_neg hl, if_neg hu, add_zero, mul_zero]

end RecognitionPhysics.Quantum.RecognitionFirst.LocalizedWeylRefinement
