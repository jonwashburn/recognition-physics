import RecognitionPhysics.Derivation.Foundation.NativePhotonFockEnergyBounds
import RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativePhotonExponentialTotality
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonEnergyWeylContinuity

open NativePhotonPhysicalField NativePhotonAnnihilationEnergy
open NativePhotonFockEnergyBounds
open NativePhotonWeightedInsertion
open NativePhotonCreation
open NativePhotonFockOperators
open RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativePhotonExponentialTotality
open scoped InnerProductSpace

local instance (n : ℕ) : NormedSpace ℂ (Sector n) := inferInstance
local instance : NormedSpace ℂ Carrier := inferInstance
local instance : NormedSpace ℝ Carrier := NormedSpace.restrictScalars ℝ ℂ _

def antiFieldValue {CE : ℝ} (hCE : 0 ≤ CE) (g : Sector 1)
    (ψ : Carrier) (hψ : HasFiniteEnergy hCE ψ) : Carrier :=
  creation (sqrtOnePhoton hCE g)
      ⟨ψ, finiteEnergy_mem_creation hCE g ψ hψ⟩ -
    annihilation (sqrtOnePhoton hCE g)
      ⟨ψ, finiteEnergy_mem_annihilation hCE g ψ hψ⟩

theorem antiFieldValue_norm_le {CE : ℝ} (hCE : 0 ≤ CE)
    (g : Sector 1) (ψ : Carrier) (hψ : HasFiniteEnergy hCE ψ) :
    ‖antiFieldValue hCE g ψ hψ‖ ≤
      ‖sqrtOnePhoton hCE g‖ * ‖ψ‖ +
        2 * (‖g‖ * Real.sqrt (energyMoment hCE ψ)) := by
  let C : Carrier := creation (sqrtOnePhoton hCE g)
    ⟨ψ, finiteEnergy_mem_creation hCE g ψ hψ⟩
  let A : Carrier := annihilation (sqrtOnePhoton hCE g)
    ⟨ψ, finiteEnergy_mem_annihilation hCE g ψ hψ⟩
  let a : ℝ := ‖sqrtOnePhoton hCE g‖ * ‖ψ‖
  let b : ℝ := ‖g‖ * Real.sqrt (energyMoment hCE ψ)
  have ha0 : 0 ≤ a := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hb0 : 0 ≤ b := mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  have ha2 : a ^ 2 = ‖sqrtOnePhoton hCE g‖ ^ 2 * ‖ψ‖ ^ 2 := by
    dsimp [a]
    rw [mul_pow]
  have hb2 : b ^ 2 = ‖g‖ ^ 2 * energyMoment hCE ψ := by
    dsimp [b]
    rw [mul_pow, Real.sq_sqrt (energyMoment_nonneg hCE ψ)]
  have hc := creation_norm_sq_le_energy hCE g ψ hψ
  have hh := annihilation_norm_sq_le_energy hCE g ψ hψ
  change ‖C‖ ^ 2 ≤ ‖sqrtOnePhoton hCE g‖ ^ 2 * ‖ψ‖ ^ 2 +
    ‖g‖ ^ 2 * energyMoment hCE ψ at hc
  change ‖A‖ ^ 2 ≤ ‖g‖ ^ 2 * energyMoment hCE ψ at hh
  rw [← ha2, ← hb2] at hc
  rw [← hb2] at hh
  have hc' : ‖C‖ ≤ a + b := by
    apply nonneg_le_nonneg_of_sq_le_sq (add_nonneg ha0 hb0)
    nlinarith [mul_nonneg ha0 hb0]
  have hh' : ‖A‖ ≤ b :=
    nonneg_le_nonneg_of_sq_le_sq hb0 (by simpa only [pow_two] using hh)
  change ‖C - A‖ ≤ a + 2 * b
  calc
    ‖C - A‖ ≤ ‖C‖ + ‖A‖ := norm_sub_le C A
    _ ≤ (a + b) + b := add_le_add hc' hh'
    _ = a + 2 * b := by ring

theorem fullWeyl_norm_sub_le_of_generator_path
    (g : Sector 1) (ψ G : Carrier)
    (hderiv : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ => fullWeyl (s • g) ψ)
        (fullWeyl (t • g) G) t) :
    ‖fullWeyl g ψ - ψ‖ ≤ ‖G‖ := by
  let path : ℝ → Carrier := fun t => fullWeyl (t • g) ψ
  let C : ℝ := ‖G‖
  have hderivWithin : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt path
        (fullWeyl (t • g) G)
        (Set.Icc (0 : ℝ) 1) t := by
    intro t ht
    have h := hderiv t
    simpa only [path] using h.hasDerivWithinAt
  have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      ‖fullWeyl (t • g) G‖ ≤ C := by
    intro t ht
    dsimp [C]
    exact le_of_eq ((fullWeyl (t • g)).norm_map G)
  have hsegment : ‖path 1 - path 0‖ ≤ C :=
    norm_image_sub_le_of_norm_deriv_le_segment_01'
      hderivWithin hbound
  have hzero : path 0 = ψ := by
    dsimp [path]
    simpa only [zero_smul] using fullWeyl_zero ψ
  have hone : path 1 = fullWeyl g ψ := by
    dsimp [path]
    simpa only [one_smul]
  rw [hone, hzero] at hsegment
  exact hsegment

theorem fullWeyl_norm_sub_le_of_generator_bound
    {CE : ℝ} (hCE : 0 ≤ CE) (g : Sector 1) (ψ G : Carrier)
    (hderiv : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ => fullWeyl (s • g) ψ)
        (fullWeyl (t • g) G) t)
    (hG : ‖G‖ ≤ ‖sqrtOnePhoton hCE g‖ * ‖ψ‖ +
      2 * (‖g‖ * Real.sqrt (energyMoment hCE ψ))) :
    ‖fullWeyl g ψ - ψ‖ ≤ ‖sqrtOnePhoton hCE g‖ * ‖ψ‖ +
      2 * (‖g‖ * Real.sqrt (energyMoment hCE ψ)) :=
  (fullWeyl_norm_sub_le_of_generator_path g ψ G hderiv).trans hG

theorem fullWeyl_segment_norm_sub_le_of_generator_path
    (a b : Sector 1) (ψ G : Carrier)
    (hderiv : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ => fullWeyl (b + s • (a - b)) ψ)
        (fullWeyl (b + t • (a - b)) G) t) :
    ‖fullWeyl a ψ - fullWeyl b ψ‖ ≤ ‖G‖ := by
  let path : ℝ → Carrier := fun t => fullWeyl (b + t • (a - b)) ψ
  let C : ℝ := ‖G‖
  have hderivWithin : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt path
        (fullWeyl (b + t • (a - b)) G)
        (Set.Icc (0 : ℝ) 1) t := by
    intro t ht
    simpa only [path] using (hderiv t).hasDerivWithinAt
  have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      ‖fullWeyl (b + t • (a - b)) G‖ ≤ C := by
    intro t ht
    dsimp [C]
    exact le_of_eq ((fullWeyl (b + t • (a - b))).norm_map G)
  have hsegment : ‖path 1 - path 0‖ ≤ C :=
    norm_image_sub_le_of_norm_deriv_le_segment_01'
      hderivWithin hbound
  have hzero : path 0 = fullWeyl b ψ := by
    dsimp [path]
    rw [zero_smul, add_zero]
  have hone : path 1 = fullWeyl a ψ := by
    dsimp [path]
    rw [one_smul]
    congr 2
    simpa [add_comm] using (sub_add_cancel a b)
  rw [hone, hzero] at hsegment
  exact hsegment

end RecognitionPhysics.Derivation.Foundation.NativePhotonEnergyWeylContinuity

end
