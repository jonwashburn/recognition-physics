import RecognitionPhysics.Derivation.Foundation.NativePhotonSpatialPosting

noncomputable section

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonSpatialPointwiseBound

open NativePhotonUnboundedDirectSum
open scoped ENNReal

variable {ι E : Type*} [NormedAddCommGroup E]

theorem norm_le_of_pointwise (f g : Carrier ι E) {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ i, ‖f i‖ ≤ C * ‖g i‖) :
    ‖f‖ ≤ C * ‖g‖ := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have hf : Summable (fun i => ‖f i‖ ^ (2 : ℕ)) := by
    simpa using (lp.memℓp f).summable hp
  have hg : Summable (fun i => ‖g i‖ ^ (2 : ℕ)) := by
    simpa using (lp.memℓp g).summable hp
  have hs : ∀ i, ‖f i‖ ^ (2 : ℕ) ≤ C ^ (2 : ℕ) * ‖g i‖ ^ (2 : ℕ) := by
    intro i
    have hi := h i
    calc
      ‖f i‖ ^ (2 : ℕ) ≤ (C * ‖g i‖) ^ (2 : ℕ) :=
        (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).2 hi
      _ = C ^ (2 : ℕ) * ‖g i‖ ^ (2 : ℕ) := by ring
  have hsum : ∑' i, ‖f i‖ ^ (2 : ℕ) ≤
      ∑' i, C ^ (2 : ℕ) * ‖g i‖ ^ (2 : ℕ) :=
    hf.tsum_le_tsum hs (hg.mul_left _)
  have hnorm : ‖f‖ ^ (2 : ℕ) ≤ C ^ (2 : ℕ) * ‖g‖ ^ (2 : ℕ) := by
    have hfn : ‖f‖ ^ (2 : ℕ) = ∑' i, ‖f i‖ ^ (2 : ℕ) := by
      simpa using lp.norm_rpow_eq_tsum hp f
    have hgn : ‖g‖ ^ (2 : ℕ) = ∑' i, ‖g i‖ ^ (2 : ℕ) := by
      simpa using lp.norm_rpow_eq_tsum hp g
    rw [hfn, hgn]
    simpa only [tsum_mul_left] using hsum
  apply (sq_le_sq₀ (norm_nonneg f) (mul_nonneg hC (norm_nonneg g))).mp
  simpa only [mul_pow] using hnorm

end RecognitionPhysics.Derivation.Foundation.NativePhotonSpatialPointwiseBound
