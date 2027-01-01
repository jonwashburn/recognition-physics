import RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativeShiftContinuum
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section

namespace RecognitionPhysics.Quantum.RecognitionFirst.LocalizedWeylRefinement

open MeasureTheory Filter
open scoped Topology

instance dyadicRange_finiteDimensional (j : ℕ) : FiniteDimensional ℂ (dyadicRange j) := by
  unfold dyadicRange
  infer_instance

instance dyadicRange_completeSpace (j : ℕ) : CompleteSpace (dyadicRange j) :=
  FiniteDimensional.complete ℂ (dyadicRange j)

def dyadicProjection (j : ℕ) : ContinuumH →L[ℂ] ContinuumH :=
  (dyadicRange j).starProjection

theorem dyadicProjection_finiteL2 (j : ℕ) (f : ZMod (dyadicSize j) → ℂ) :
    dyadicProjection j (finiteL2 (dyadicSize j) f) = finiteL2 (dyadicSize j) f := by
  apply Submodule.starProjection_eq_self_iff.mpr
  exact ⟨WithLp.toLp 2 f, rfl⟩

theorem dyadicProjection_tendsto (f : ContinuumH) :
    Tendsto (fun j => dyadicProjection j f) atTop (𝓝 f) := by
  apply Submodule.starProjection_tendsto_self dyadicRange dyadicRange_monotone f
  have hd : dyadicSpan.topologicalClosure = ⊤ :=
    Submodule.dense_iff_topologicalClosure_eq_top.mp dyadicSpan_dense
  change ⊤ ≤ dyadicSpan.topologicalClosure
  rw [hd]

theorem projected_tendsto (C : ℕ → ContinuumH →L[ℂ] ContinuumH) (f g : ContinuumH)
    (hC : ∀ j u, ‖C j u‖ ≤ ‖u‖) (hlim : Tendsto (fun j => C j f) atTop (𝓝 g)) :
    Tendsto (fun j => C j (dyadicProjection j f)) atTop (𝓝 g) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hp := tendsto_iff_norm_sub_tendsto_zero.mp (dyadicProjection_tendsto f)
  have hc := tendsto_iff_norm_sub_tendsto_zero.mp hlim
  have hb (j : ℕ) : ‖C j (dyadicProjection j f) - g‖ ≤
      ‖dyadicProjection j f - f‖ + ‖C j f - g‖ := by
    have ht : ‖C j (dyadicProjection j f) - g‖ ≤
        ‖C j (dyadicProjection j f) - C j f‖ + ‖C j f - g‖ := by
      simpa only [dist_eq_norm] using dist_triangle (C j (dyadicProjection j f)) (C j f) g
    have he : C j (dyadicProjection j f) - C j f = C j (dyadicProjection j f - f) :=
      ((C j).map_sub (dyadicProjection j f) f).symm
    rw [he] at ht
    have hbound : ‖C j (dyadicProjection j f - f)‖ ≤ ‖dyadicProjection j f - f‖ :=
      hC j (dyadicProjection j f - f)
    exact le_trans ht (add_le_add hbound (le_refl ‖C j f - g‖))
  exact squeeze_zero (fun _ => norm_nonneg _) hb (by simpa only [zero_add] using hp.add hc)

end RecognitionPhysics.Quantum.RecognitionFirst.LocalizedWeylRefinement
