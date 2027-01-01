import RecognitionPhysics.Derivation.Foundation.NativePhotonWeylGenerator
import RecognitionPhysics.Derivation.Foundation.NativePhotonEnergyWeylContinuity
import RecognitionPhysics.Derivation.Foundation.NativePhotonExponentialEnergyDensity

noncomputable section
namespace RecognitionPhysics.Derivation.Foundation.NativePhotonFiniteEnergyWeylBound

open NativePhotonPhysicalField NativePhotonAnnihilationEnergy NativePhotonWeightedInsertion
open NativePhotonFiniteSpanEnergy NativePhotonWeylGenerator
open NativePhotonEnergyWeylContinuity NativePhotonExponentialEnergyDensity
open RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativePhotonFiniteWeyl
open RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativePhotonExponentialTotality
open Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000

local instance (n : ℕ) : NormedSpace ℂ (Sector n) := inferInstance
local instance : NormedSpace ℂ Carrier := inferInstance

theorem exponentialSpan_weyl_norm_bound {CE : ℝ} (hCE : 0 ≤ CE)
    (g : Sector 1) (ψ : exponentialSpan) :
    ‖fullWeyl (sqrtOnePhoton hCE g) (ψ : Carrier) - (ψ : Carrier)‖ ≤
      ‖sqrtOnePhoton hCE g‖ * ‖(ψ : Carrier)‖ +
        2 * (‖g‖ * Real.sqrt (energyMoment hCE (ψ : Carrier))) := by
  have hψ : HasFiniteEnergy hCE (ψ : Carrier) :=
    freeEnergy_hasFiniteEnergy hCE ⟨(ψ : Carrier), exponentialSpan_mem_freeEnergy hCE ψ⟩
  have hn := fullWeyl_norm_sub_le_of_generator_path (sqrtOnePhoton hCE g)
    (ψ : Carrier) (spanAntiField (sqrtOnePhoton hCE g) ψ)
    (fun t => exponentialSpan_weyl_hasDerivAt (sqrtOnePhoton hCE g) ψ t)
  have heq : spanAntiField (sqrtOnePhoton hCE g) ψ =
      antiFieldValue hCE g (ψ : Carrier) hψ := rfl
  rw [heq] at hn
  exact hn.trans (antiFieldValue_norm_le hCE g (ψ : Carrier) hψ)

theorem fullWeyl_finiteEnergy_norm_bound {CE : ℝ} (hCE : 0 ≤ CE)
    (g : Sector 1) (ψ : Carrier) (hψ : HasFiniteEnergy hCE ψ) :
    ‖fullWeyl (sqrtOnePhoton hCE g) ψ - ψ‖ ≤
      ‖sqrtOnePhoton hCE g‖ * ‖ψ‖ +
        2 * (‖g‖ * Real.sqrt (energyMoment hCE ψ)) := by
  obtain ⟨u, hu, hE⟩ := actual_exponential_energy_approximants hCE ψ hψ
  have hw := ((fullWeyl (sqrtOnePhoton hCE g)).continuous.tendsto ψ).comp hu
  have hleft := (hw.sub hu).norm
  have hright := (hu.norm.const_mul ‖sqrtOnePhoton hCE g‖).add
    ((hE.sqrt.const_mul ‖g‖).const_mul 2)
  exact le_of_tendsto_of_tendsto' hleft hright
    (fun k => exponentialSpan_weyl_norm_bound hCE g (u k))

theorem fullWeyl_energy_ball_bound {CE : ℝ} (hCE : 0 ≤ CE)
    (g : Sector 1) (ψ : Carrier) (hψ : HasFiniteEnergy hCE ψ)
    (hnorm : ‖ψ‖ = 1) {M : ℝ} (hM : energyMoment hCE ψ ≤ M) :
    ‖fullWeyl (sqrtOnePhoton hCE g) ψ - ψ‖ ≤
      ‖sqrtOnePhoton hCE g‖ + 2 * (‖g‖ * Real.sqrt M) := by
  have h := fullWeyl_finiteEnergy_norm_bound hCE g ψ hψ
  rw [hnorm, mul_one] at h
  apply h.trans
  exact _root_.add_le_add le_rfl
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hM) (norm_nonneg g)) (by norm_num))

theorem real_ray_cocycle (z : Sector 1) (s t : ℝ) :
    cocycle ((s : ℂ) • z) ((t : ℂ) • z) = 1 := by
  unfold cocycle
  simp only [inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow]
  have him : (((t : ℂ) * ((s : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ))).im) = 0 := by
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, zero_mul, add_zero]
  change Complex.exp (-Complex.I *
    (((t : ℂ) * ((s : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ))).im : ℂ)) = 1
  rw [him, Complex.ofReal_zero, mul_zero, Complex.exp_zero]

theorem real_ray_norm_sub (z : Sector 1) (s t : ℝ) (ψ : Carrier) :
    ‖fullWeyl ((s : ℂ) • z) ψ - fullWeyl ((t : ℂ) • z) ψ‖ =
      ‖fullWeyl (((s - t : ℝ) : ℂ) • z) ψ - ψ‖ := by
  have hw : fullWeyl ((t : ℂ) • z)
      (fullWeyl (((s - t : ℝ) : ℂ) • z) ψ) = fullWeyl ((s : ℂ) • z) ψ := by
    rw [fullWeyl_comp, real_ray_cocycle, one_smul]
    congr 2
    rw [← add_smul]
    congr 1
    push_cast
    ring
  rw [← hw, ← map_sub]
  exact (fullWeyl ((t : ℂ) • z)).norm_map _

theorem fullWeyl_real_ray_bound {CE : ℝ} (hCE : 0 ≤ CE)
    (g : Sector 1) (s t : ℝ) (ψ : Carrier) (hψ : HasFiniteEnergy hCE ψ) :
    ‖fullWeyl ((s : ℂ) • sqrtOnePhoton hCE g) ψ -
      fullWeyl ((t : ℂ) • sqrtOnePhoton hCE g) ψ‖ ≤
      |s-t| * (‖sqrtOnePhoton hCE g‖ * ‖ψ‖ +
        2 * (‖g‖ * Real.sqrt (energyMoment hCE ψ))) := by
  rw [real_ray_norm_sub]
  have h := fullWeyl_finiteEnergy_norm_bound hCE (((s-t : ℝ) : ℂ) • g) ψ hψ
  rw [map_smul] at h
  simp only [norm_smul, Complex.norm_real, Real.norm_eq_abs] at h
  convert h using 1 <;> ring

end RecognitionPhysics.Derivation.Foundation.NativePhotonFiniteEnergyWeylBound
end
