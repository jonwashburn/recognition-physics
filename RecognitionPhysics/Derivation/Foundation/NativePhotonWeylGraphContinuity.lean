import RecognitionPhysics.Derivation.Foundation.NativePhotonSourceProfileLinearity
import RecognitionPhysics.Derivation.Foundation.NativePhotonStrongWeylContinuity
import RecognitionPhysics.Derivation.Foundation.NativePhotonRawWeylCovariance

noncomputable section
set_option maxHeartbeats 800000

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonWeylGraphContinuity

open Filter NativePhotonPhysicalField NativePhotonWeightedInsertion
open NativePhotonFieldRelativeBound NativePhotonFockEnergyBounds
open NativePhotonAnnihilationEnergy NativePhotonDiagonalSources
open NativePhotonStrongWeylContinuity NativePhotonRawWeylCovariance
open NativePhotonWeylSourceConjugacy NativePhotonSourceHamiltonian
open RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativePhotonExponentialTotality
open scoped Topology

local instance (n : ℕ) : NormedSpace ℂ (Sector n) := inferInstance
local instance : NormedSpace ℂ Carrier := inferInstance

theorem sourceFieldOnFree_sub_profile {CE : ℝ} (hCE : 0 ≤ CE)
    (z w : Sector 1) (ψ : (freeEnergy hCE).domain) :
    sourceFieldOnFree hCE (z - w) ψ =
      sourceFieldOnFree hCE z ψ - sourceFieldOnFree hCE w ψ := by
  have hn := sourceFieldOnFree_real_smul_profile hCE (-1) w ψ
  simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_smul, one_smul] at hn
  simpa only [sub_eq_add_neg, sourceFieldOnFree_add_profile, hn]

theorem sourceFieldOnFree_profile_norm_le {CE : ℝ} (hCE : 0 ≤ CE)
    (z : Sector 1) (ψ : (freeEnergy hCE).domain) :
    ‖sourceFieldOnFree hCE z ψ‖ ≤
      (‖energy hCE 1‖ * ‖(ψ : Carrier)‖ +
        2 * (‖sqrtOnePhoton hCE‖ *
          Real.sqrt (energyMoment hCE (ψ : Carrier)))) * ‖z‖ := by
  calc
    _ ≤ ‖energy hCE 1 z‖ * ‖(ψ : Carrier)‖ +
        2 * (‖sqrtOnePhoton hCE z‖ *
          Real.sqrt (energyMoment hCE (ψ : Carrier))) :=
      sourceFieldValue_norm_le hCE z (ψ : Carrier)
        (freeEnergy_hasFiniteEnergy hCE ψ)
    _ ≤ (‖energy hCE 1‖ * ‖z‖) * ‖(ψ : Carrier)‖ +
        2 * ((‖sqrtOnePhoton hCE‖ * ‖z‖) *
          Real.sqrt (energyMoment hCE (ψ : Carrier))) := by
      exact _root_.add_le_add
        (mul_le_mul_of_nonneg_right ((energy hCE 1).le_opNorm z) (norm_nonneg _))
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right ((sqrtOnePhoton hCE).le_opNorm z)
            (Real.sqrt_nonneg _)) (by norm_num))
    _ = _ := by ring

theorem sourceFieldOnFree_profile_continuous {CE : ℝ} (hCE : 0 ≤ CE)
    (ψ : (freeEnergy hCE).domain) :
    Continuous (fun z : Sector 1 => sourceFieldOnFree hCE z ψ) := by
  let K : ℝ := ‖energy hCE 1‖ * ‖(ψ : Carrier)‖ +
    2 * (‖sqrtOnePhoton hCE‖ * Real.sqrt (energyMoment hCE (ψ : Carrier)))
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hL : LipschitzWith ⟨K, hK⟩
      (fun z : Sector 1 => sourceFieldOnFree hCE z ψ) := by
    apply LipschitzWith.of_dist_le_mul
    intro z w
    simpa only [dist_eq_norm, ← sourceFieldOnFree_sub_profile, K]
      using sourceFieldOnFree_profile_norm_le hCE (z - w) ψ
  exact hL.continuous

theorem fullWeyl_apply_tendsto {α : Type*} {l : Filter α}
    {z : α → Sector 1} {u : α → Carrier} {w : Sector 1} {ψ : Carrier}
    (hz : Tendsto z l (𝓝 w)) (hu : Tendsto u l (𝓝 ψ)) :
    Tendsto (fun k => fullWeyl (z k) (u k)) l (𝓝 (fullWeyl w ψ)) := by
  have hw := ((fullWeyl_continuous ψ).tendsto w).comp hz
  have ht : Tendsto (fun k => ‖u k - ψ‖ +
      ‖fullWeyl (z k) ψ - fullWeyl w ψ‖) l (𝓝 0) := by
    simpa only [add_zero] using
      (tendsto_iff_norm_sub_tendsto_zero.mp hu).add
        (tendsto_iff_norm_sub_tendsto_zero.mp hw)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) _ ht
  intro k
  calc
    _ ≤ ‖fullWeyl (z k) (u k) - fullWeyl (z k) ψ‖ +
        ‖fullWeyl (z k) ψ - fullWeyl w ψ‖ := by
      simpa only [dist_eq_norm] using dist_triangle
        (fullWeyl (z k) (u k)) (fullWeyl (z k) ψ) (fullWeyl w ψ)
    _ = _ := by rw [← map_sub, (fullWeyl (z k)).norm_map]

theorem freeEnergy_domainWeyl_continuous {CE : ℝ} (hCE : 0 ≤ CE)
    (ψ : (freeEnergy hCE).domain) :
    Continuous (fun z : Sector 1 => freeEnergy hCE (domainWeyl hCE z ψ)) := by
  have hS := sourceFieldOnFree_profile_continuous hCE ψ
  have hC : Continuous (fun z : Sector 1 => (compensation hCE z 1 : ℂ)) := by
    unfold compensation
    fun_prop
  have hH : Continuous (fun z : Sector 1 => hamiltonian hCE z 1 ψ) := by
    simpa only [hamiltonian_apply, Complex.ofReal_one, one_smul] using
      (continuous_const.add hS).add (hC.smul continuous_const)
  have he (z : Sector 1) : freeEnergy hCE (domainWeyl hCE z ψ) =
      fullWeyl z (hamiltonian hCE z 1 ψ) := by
    have h := congrArg (fullWeyl z) (hamiltonian_eq_weyl_freeEnergy hCE z ψ)
    simpa only [LinearIsometryEquiv.apply_symm_apply] using h.symm
  rw [continuous_iff_continuousAt]
  intro z
  simpa only [he] using
    fullWeyl_apply_tendsto tendsto_id (hH.tendsto z)

theorem domainWeyl_graph_continuous {CE : ℝ} (hCE : 0 ≤ CE)
    (ψ : (freeEnergy hCE).domain) :
    Continuous (fun z : Sector 1 =>
      ((domainWeyl hCE z ψ : Carrier), freeEnergy hCE (domainWeyl hCE z ψ))) :=
  (fullWeyl_continuous (ψ : Carrier)).prodMk
    (freeEnergy_domainWeyl_continuous hCE ψ)

end RecognitionPhysics.Derivation.Foundation.NativePhotonWeylGraphContinuity
