import RecognitionPhysics.Derivation.Quantum.CubeExactControlBasis
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section
namespace RecognitionPhysics.Derivation.Quantum.CubeExactExponentialReachability
open NormedSpace Filter CubeExactTangentLie CubeExactControlBasis
open RecognitionFirst.NativeCommonUnitaryProductLimit
open scoped Topology
variable {D : Type*} [CStarAlgebra D] [Nontrivial D] [FiniteDimensional ℝ D]

theorem exp_mem_of_full_tangent (G : Submonoid D)
    (hunit : ∀ U ∈ G, U ∈ unitary D)
    (hfull : ∀ X ∈ skewAdjoint D, X ∈ tangent G)
    {X : D} (hX : X ∈ skewAdjoint D) (t : ℝ) :
    exp ℝ (t • X) ∈ G := by
  have ht : Tendsto (fun n : ℕ => t / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa only [mul_one_div, mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul t
  have he : Tendsto (fun n : ℕ => exp ℝ ((t / ((n : ℝ) + 1)) • X))
      atTop (𝓝 (1 : D)) := by
    simpa using (hasDerivAt_exp_smul_const X (0 : ℝ)).continuousAt.tendsto.comp ht
  have hlocal := local_reachable_of_full_tangent G hunit hfull
  have hm : ∀ᶠ n : ℕ in atTop, exp ℝ ((t / ((n : ℝ) + 1)) • X) ∈ G := by
    filter_upwards [he.eventually hlocal] with n hn
    exact hn (exp_mem_unitary_of_mem_skewAdjoint ℝ
      ((skewAdjoint.submodule ℝ D).smul_mem _ hX))
  obtain ⟨n, hn⟩ := hm.exists
  have hp := G.pow_mem hn (n + 1)
  rwa [exponential_step_power] at hp

end RecognitionPhysics.Derivation.Quantum.CubeExactExponentialReachability
