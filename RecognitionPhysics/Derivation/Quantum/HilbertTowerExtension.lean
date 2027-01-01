import Mathlib.Algebra.Colimit.Module
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.Normed.Operator.LinearIsometry

namespace RecognitionPhysics.Derivation.Quantum.HilbertTowerExtension
noncomputable section
universe u v w

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {H : ℕ → Type u} [∀ n, NormedAddCommGroup (H n)]
  [∀ n, NormedSpace 𝕜 (H n)]
variable {K : Type v} [NormedAddCommGroup K] [NormedSpace 𝕜 K]
variable {F : Type w} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]

theorem boundedExtension
    (a : ∀ n m, n ≤ m → H n →ₗ[𝕜] H m)
    [DirectedSystem H (fun n m h => a n m h)]
    (j : ∀ n, H n →ₗᵢ[𝕜] K)
    (hj : ∀ n m (h : n ≤ m) (x : H n), j m (a n m h x) = j n x)
    (hd : DenseRange (fun z : Σ n, H n => j z.1 z.2))
    (T : ∀ n, H n →L[𝕜] F)
    (hT : ∀ n m (h : n ≤ m) (x : H n), T m (a n m h x) = T n x)
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ n (x : H n), ‖T n x‖ ≤ C * ‖x‖) :
    ∃ U : K →L[𝕜] F,
      (∀ n (x : H n), U (j n x) = T n x) ∧
      ‖U‖ ≤ C ∧
      ∀ W : K →L[𝕜] F,
        (∀ n (x : H n), W (j n x) = T n x) → W = U := by
  let D := Module.DirectLimit H a
  let e : D →ₗ[𝕜] K := Module.DirectLimit.lift 𝕜 ℕ H a
    (fun n => (j n).toLinearMap) hj
  let f : D →ₗ[𝕜] F := Module.DirectLimit.lift 𝕜 ℕ H a
    (fun n => (T n).toLinearMap) hT
  have he (n : ℕ) (x : H n) :
      e (Module.DirectLimit.of 𝕜 ℕ H a n x) = j n x := by
    exact Module.DirectLimit.lift_of (fun n => (j n).toLinearMap) hj x
  have hf (n : ℕ) (x : H n) :
      f (Module.DirectLimit.of 𝕜 ℕ H a n x) = T n x := by
    exact Module.DirectLimit.lift_of (fun n => (T n).toLinearMap) hT x
  have hed : DenseRange (e : D → K) := by
    refine Dense.mono ?_ hd
    rintro _ ⟨⟨n, x⟩, rfl⟩
    exact ⟨Module.DirectLimit.of 𝕜 ℕ H a n x, he n x⟩
  have hfe : ∀ z : D, ‖f z‖ ≤ C * ‖e z‖ := by
    intro z
    obtain ⟨n, x, rfl⟩ := Module.DirectLimit.exists_of z
    rw [hf, he, (j n).norm_map]
    exact hbound n x
  let U : K →L[𝕜] F := f.extendOfNorm e
  have hU : ∀ n (x : H n), U (j n x) = T n x := by
    intro n x
    rw [← he n x]
    exact (LinearMap.extendOfNorm_eq hed ⟨C, hfe⟩ _).trans (hf n x)
  refine ⟨U, hU, ?_, ?_⟩
  · exact LinearMap.opNorm_extendOfNorm_le hed hC hfe
  · intro W hW
    apply ContinuousLinearMap.coeFn_injective
    apply hd.equalizer W.continuous U.continuous
    funext z
    rcases z with ⟨n, x⟩
    exact (hW n x).trans (hU n x).symm

end
end RecognitionPhysics.Derivation.Quantum.HilbertTowerExtension
