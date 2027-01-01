import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Exponential

noncomputable section
namespace RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps

theorem commute_of_exponential_interval {A : Type*} [NormedRing A]
    [NormedAlgebra ℝ A] [CompleteSpace A] (Q G : A) {epsilon : ℝ}
    (he : 0 < epsilon)
    (hf : ∀ s ∈ Set.Icc (0 : ℝ) epsilon,
      Commute Q (NormedSpace.exp ℝ (s • G))) : Commute Q G := by
  have hd : HasDerivAt (fun s : ℝ => NormedSpace.exp ℝ (s • G)) G 0 := by
    simpa only [zero_smul, NormedSpace.exp_zero, one_mul] using
      hasDerivAt_exp_smul_const G (0 : ℝ)
  have hL := (hd.const_mul Q).hasDerivWithinAt (s := Set.Icc (0 : ℝ) epsilon)
  have hR := (hd.mul_const Q).hasDerivWithinAt (s := Set.Icc (0 : ℝ) epsilon)
  have hR' : HasDerivWithinAt
      (fun s : ℝ => Q * NormedSpace.exp ℝ (s • G)) (G * Q)
      (Set.Icc 0 epsilon) 0 :=
    hR.congr_of_mem (fun s hs => (hf s hs).eq) ⟨le_rfl, he.le⟩
  have hu := uniqueDiffOn_Icc he (0 : ℝ)
    (show (0 : ℝ) ∈ Set.Icc 0 epsilon from ⟨le_rfl, he.le⟩)
  exact (hL.derivWithin hu).symm.trans (hR'.derivWithin hu)

end RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
