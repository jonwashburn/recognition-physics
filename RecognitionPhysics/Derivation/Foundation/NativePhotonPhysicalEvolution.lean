import RecognitionPhysics.Derivation.Foundation.NativePhotonPhysicalField
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Operator.NormedSpace

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonPhysicalEvolution

open MeasureTheory
open NativePhotonDispersion NativePhotonMomentumMeasure NativePhotonFreeField
open NativePhotonPhysicalField

noncomputable section

set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 50000

instance sectorComplexNormedSpace (n : ℕ) : NormedSpace ℂ (Sector n) :=
  (physicalSubmodule n).normedSpace

instance sectorRealNormedSpace (n : ℕ) : NormedSpace ℝ (Sector n) :=
  NormedSpace.restrictScalars ℝ ℂ (Sector n)

instance sectorEndNormedRing (n : ℕ) : NormedRing (Sector n →L[ℂ] Sector n) :=
  ContinuousLinearMap.toNormedRing

instance sectorEndRealNormedSpace (n : ℕ) : NormedSpace ℝ (Sector n →L[ℂ] Sector n) :=
  NormedSpace.restrictScalars ℝ ℂ (Sector n →L[ℂ] Sector n)

instance sectorEndRealNormedAlgebra (n : ℕ) : NormedAlgebra ℝ (Sector n →L[ℂ] Sector n) :=
  NormedAlgebra.complexToReal

instance sectorEndTopologicalRing (n : ℕ) : IsTopologicalRing (Sector n →L[ℂ] Sector n) :=
  NonUnitalSeminormedRing.toIsTopologicalRing

instance sectorEndRealStarModule (n : ℕ) : StarModule ℝ (Sector n →L[ℂ] Sector n) :=
  StarModule.complexToReal

def generator {CE : ℝ} (hCE : 0 ≤ CE) (n : ℕ) : Sector n →L[ℂ] Sector n :=
  (-Complex.I) • energy hCE n

theorem generator_skewAdjoint {CE : ℝ} (hCE : 0 ≤ CE) (n : ℕ) :
    generator hCE n ∈ skewAdjoint (Sector n →L[ℂ] Sector n) := by
  rw [skewAdjoint.mem_iff]
  simp only [generator, star_smul, star_neg, Complex.star_def,
    Complex.conj_I, neg_neg, (energy_isSelfAdjoint hCE n).star_eq]
  simpa only [neg_neg] using (neg_smul (-Complex.I) (energy hCE n))

def evolution {CE : ℝ} (hCE : 0 ≤ CE) (n : ℕ) (t : ℝ) :
    Sector n →L[ℂ] Sector n :=
  NormedSpace.exp ℝ (t • generator hCE n)

theorem evolution_zero {CE : ℝ} (hCE : 0 ≤ CE) (n : ℕ) :
    evolution hCE n 0 = 1 := by
  rw [evolution, zero_smul, NormedSpace.exp_zero]

theorem evolution_add {CE : ℝ} (hCE : 0 ≤ CE) (n : ℕ) (s t : ℝ) :
    evolution hCE n (s + t) = evolution hCE n s * evolution hCE n t := by
  unfold evolution
  rw [add_smul]
  apply NormedSpace.exp_add_of_commute
  show (s • generator hCE n) * (t • generator hCE n) =
    (t • generator hCE n) * (s • generator hCE n)
  simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, mul_comm s t]

theorem evolution_mem_unitary {CE : ℝ} (hCE : 0 ≤ CE) (n : ℕ) (t : ℝ) :
    evolution hCE n t ∈ unitary (Sector n →L[ℂ] Sector n) := by
  have hs : star (evolution hCE n t) = evolution hCE n (-t) := by
    rw [evolution, NormedSpace.star_exp (𝕂 := ℝ) (t • generator hCE n), star_smul, star_trivial,
      skewAdjoint.mem_iff.mp (generator_skewAdjoint hCE n)]
    congr 1
    rw [smul_neg, neg_smul]
  rw [Unitary.mem_iff, hs, ← evolution_add, ← evolution_add,
    neg_add_cancel, add_neg_cancel, evolution_zero]
  exact ⟨rfl, rfl⟩

theorem evolution_norm {CE : ℝ} (hCE : 0 ≤ CE) (n : ℕ) (t : ℝ) (f : Sector n) :
    ‖evolution hCE n t f‖ = ‖f‖ :=
  ContinuousLinearMap.norm_map_of_mem_unitary (evolution_mem_unitary hCE n t) f

theorem evolution_inner {CE : ℝ} (hCE : 0 ≤ CE) (n : ℕ) (t : ℝ)
    (f g : Sector n) :
    inner ℂ (evolution hCE n t f) (evolution hCE n t g) = inner ℂ f g :=
  ContinuousLinearMap.inner_map_map_of_mem_unitary (evolution_mem_unitary hCE n t) f g

theorem evolution_neg_left {CE : ℝ} (hCE : 0 ≤ CE) (n : ℕ) (t : ℝ) :
    evolution hCE n (-t) * evolution hCE n t = 1 := by
  rw [← evolution_add, neg_add_cancel, evolution_zero]

theorem evolution_neg_right {CE : ℝ} (hCE : 0 ≤ CE) (n : ℕ) (t : ℝ) :
    evolution hCE n t * evolution hCE n (-t) = 1 := by
  rw [← evolution_add, add_neg_cancel, evolution_zero]

theorem evolution_hasDerivAt {CE : ℝ} (hCE : 0 ≤ CE) (n : ℕ) (t : ℝ) :
    HasDerivAt (evolution hCE n) (generator hCE n * evolution hCE n t) t :=
  hasDerivAt_exp_smul_const' (generator hCE n) t

theorem evolution_continuous {CE : ℝ} (hCE : 0 ≤ CE) (n : ℕ) :
    Continuous (evolution hCE n) :=
  continuous_iff_continuousAt.mpr fun t => (evolution_hasDerivAt hCE n t).continuousAt

theorem evolution_apply_hasDerivAt {CE : ℝ} (hCE : 0 ≤ CE) (n : ℕ)
    (t : ℝ) (f : Sector n) :
    HasDerivAt (fun s => evolution hCE n s f)
      ((-Complex.I) • energy hCE n (evolution hCE n t f)) t := by
  simpa only [map_zero, add_zero, ContinuousLinearMap.mul_apply,
    generator, ContinuousLinearMap.smul_apply] using
    ((((ContinuousLinearMap.apply ℂ (Sector n) f).restrictScalars ℝ).hasFDerivAt).comp_hasDerivAt
      t (evolution_hasDerivAt hCE n t))

theorem evolution_physical {CE : ℝ} (hCE : 0 ≤ CE) (n : ℕ) (t : ℝ) (f : Sector n) :
    (∀ σ : Equiv.Perm (Fin n), NativePhotonBosonicSector.permutation n σ
      (evolution hCE n t f : RawSector n) = (evolution hCE n t f : RawSector n)) ∧
    (∀ᵐ k ∂sectorMeasure n, ∀ (j : Fin n) (p : Fin n → Fin 3),
      NativePhotonTransverseSector.divergenceValue n j p k
        ((evolution hCE n t f : RawSector n) k) = 0) :=
  (mem_physicalSubmodule n _).mp (evolution hCE n t f).property

theorem evolution_energy_ae {CE : ℝ} (hCE : 0 ≤ CE) (n : ℕ)
    (t : ℝ) (f : Sector n) :
    (energy hCE n (evolution hCE n t f) : RawSector n) =ᵐ[sectorMeasure n]
      fun k => (sectorEnergy CE n k : ℂ) • ((evolution hCE n t f : RawSector n) k) :=
  energy_ae hCE n (evolution hCE n t f)

end
end RecognitionPhysics.Derivation.Foundation.NativePhotonPhysicalEvolution
