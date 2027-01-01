import RecognitionPhysics.Derivation.Foundation.NativePhotonSourceHamiltonian

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonCoherentResidual

open MeasureTheory
open NativePhotonDispersion NativePhotonMomentumMeasure NativePhotonFreeField
open NativePhotonPhysicalField NativePhotonCreation NativePhotonTensorInsertion
open NativePhotonSymmetrization NativePhotonCoordinateEnergy
open NativePhotonWeightedInsertion NativePhotonAnnihilationEnergy
open NativePhotonFockOperators NativePhotonFockNumberBounds
open NativePhotonFockEnergyBounds NativePhotonSourceForm NativePhotonSourceHamiltonian
open scoped ENNReal InnerProductSpace
noncomputable section

def residual {CE : ℝ} (hCE : 0 ≤ CE) (z : Sector 1)
    (q : ℝ) (ψ : Carrier) (n : ℕ) : RawSector (n + 1) :=
  (Real.sqrt (n + 1) : ℂ) •
      sqrtCoordinateEnergy hCE (n + 1) 0 (ψ (n + 1) : RawSector (n + 1)) +
    (q : ℂ) • insert n (sqrtOnePhoton hCE z) (ψ n)

theorem residual_norm_sq {CE : ℝ} (hCE : 0 ≤ CE)
    (z : Sector 1) (q : ℝ) (ψ : Carrier) (n : ℕ) :
    ‖residual hCE z q ψ n‖ ^ 2 =
      (inner ℂ (ψ (n + 1)) (energy hCE (n + 1) (ψ (n + 1)))).re +
      2 * q * (inner ℂ (ψ n)
        (annihilateSector n (energy hCE 1 z) (ψ (n + 1)))).re +
      compensation hCE z q * ‖ψ n‖ ^ 2 := by
  let A : RawSector (n + 1) := (Real.sqrt (n + 1) : ℂ) •
    sqrtCoordinateEnergy hCE (n + 1) 0 (ψ (n + 1) : RawSector (n + 1))
  let I : RawSector (n + 1) := insert n (sqrtOnePhoton hCE z) (ψ n)
  have hA : ‖A‖ ^ 2 =
      (inner ℂ (ψ (n + 1)) (energy hCE (n + 1) (ψ (n + 1)))).re := by
    change ‖(Real.sqrt (n + 1) : ℂ) • sqrtCoordinateEnergy hCE (n + 1) 0
      (ψ (n + 1) : RawSector (n + 1))‖ ^ 2 = _
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ n + 1)]
    simpa only [Nat.cast_add, Nat.cast_one] using
      physical_energy_identity hCE n (ψ (n + 1))
  have hQ : ‖(q : ℂ) • I‖ ^ 2 = compensation hCE z q * ‖ψ n‖ ^ 2 := by
    change ‖(q : ℂ) • insert n (sqrtOnePhoton hCE z) (ψ n)‖ ^ 2 = _
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, sq_abs, insert_norm, mul_pow]
    change q ^ 2 * (‖sqrtOnePhoton hCE z‖ ^ 2 * ‖ψ n‖ ^ 2) =
      compensation hCE z q * ‖ψ n‖ ^ 2
    unfold compensation
    ring
  have hp := annihilateSector_sqrt_inner hCE n
    (sqrtOnePhoton hCE z) (ψ n) (ψ (n + 1))
  rw [sqrtOnePhoton_square] at hp
  have hcross : (inner ℂ I A).re =
      (inner ℂ (ψ n) (annihilateSector n (energy hCE 1 z) (ψ (n + 1)))).re := by
    change (inner ℂ (insert n (sqrtOnePhoton hCE z) (ψ n))
      ((Real.sqrt (n + 1) : ℂ) • sqrtCoordinateEnergy hCE (n + 1) 0
        (ψ (n + 1) : RawSector (n + 1)))).re = _
    rw [inner_smul_right]
    exact congrArg Complex.re hp.symm
  change ‖A + (q : ℂ) • I‖ ^ 2 = _
  rw [add_comm A, norm_add_sq (𝕜 := ℂ), hQ, hA,
    inner_smul_left, Complex.conj_ofReal]
  simp only [RCLike.re_eq_complex_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [hcross]
  ring

theorem hasSum_residual_norm_sq {CE : ℝ} (hCE : 0 ≤ CE)
    (z : Sector 1) (q : ℝ) (ψ : Carrier) (hψ : HasFiniteEnergy hCE ψ) :
    HasSum (fun n => ‖residual hCE z q ψ n‖ ^ 2)
      (compensatedEnergy hCE z q ψ hψ) := by
  have hp := RCLike.hasSum_re ℂ
    (lp.hasSum_inner (𝕜 := ℂ) ψ (sourceValue hCE z ψ hψ))
  change HasSum (fun n => (inner ℂ (ψ n)
      (annihilateSector n (energy hCE 1 z) (ψ (n + 1)))).re)
    (sourcePairing hCE z ψ hψ) at hp
  have hs := ((hasSum_energy_succ hCE ψ hψ).add (hp.mul_left (2 * q))).add
    ((hasSum_norm_sq ψ).mul_left (compensation hCE z q))
  simpa only [residual_norm_sq, compensatedEnergy, compensation] using hs

theorem compensatedEnergy_eq_tsum_residual_norm_sq {CE : ℝ}
    (hCE : 0 ≤ CE) (z : Sector 1) (q : ℝ)
    (ψ : Carrier) (hψ : HasFiniteEnergy hCE ψ) :
    compensatedEnergy hCE z q ψ hψ = ∑' n, ‖residual hCE z q ψ n‖ ^ 2 :=
  (hasSum_residual_norm_sq hCE z q ψ hψ).tsum_eq.symm

theorem hasSum_residual_norm_sq_hamiltonian {CE : ℝ}
    (hCE : 0 ≤ CE) (z : Sector 1) (q : ℝ)
    (ψ : (hamiltonian hCE z q).domain) :
    HasSum (fun n => ‖residual hCE z q (ψ : Carrier) n‖ ^ 2)
      (inner ℂ (ψ : Carrier) (hamiltonian hCE z q ψ)).re := by
  have hs := hasSum_residual_norm_sq hCE z q (ψ : Carrier)
    (freeEnergy_hasFiniteEnergy hCE ψ)
  convert hs using 1
  rw [hamiltonian_expectation, sourceFieldValue_re_inner]
  unfold compensatedEnergy compensation
  ring

theorem hamiltonian_expectation_eq_tsum_residual_norm_sq {CE : ℝ}
    (hCE : 0 ≤ CE) (z : Sector 1) (q : ℝ)
    (ψ : (hamiltonian hCE z q).domain) :
    (inner ℂ (ψ : Carrier) (hamiltonian hCE z q ψ)).re =
      ∑' n, ‖residual hCE z q (ψ : Carrier) n‖ ^ 2 :=
  (hasSum_residual_norm_sq_hamiltonian hCE z q ψ).tsum_eq.symm

theorem residual_eq_zero_of_hamiltonian_eq_zero {CE : ℝ}
    (hCE : 0 ≤ CE) (z : Sector 1) (q : ℝ)
    (ψ : (hamiltonian hCE z q).domain)
    (hψ : hamiltonian hCE z q ψ = 0) (n : ℕ) :
    residual hCE z q (ψ : Carrier) n = 0 := by
  have hs := hasSum_residual_norm_sq_hamiltonian hCE z q ψ
  rw [hψ, inner_zero_right, Complex.zero_re] at hs
  have hle : ‖residual hCE z q (ψ : Carrier) n‖ ^ 2 ≤ 0 :=
    le_hasSum hs n (fun _ _ => sq_nonneg _)
  have hz : ‖residual hCE z q (ψ : Carrier) n‖ ^ 2 = 0 :=
    le_antisymm hle (sq_nonneg _)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hz)

theorem sqrtCoordinateEnergy_first_injective {CE : ℝ} (hCE : 0 < CE) (n : ℕ) :
    Function.Injective (sqrtCoordinateEnergy hCE.le (n + 1) 0) := by
  have hfirst : ∀ᵐ k ∂sectorMeasure (n + 1), 0 < frequency CE (k 0) :=
    (Measure.tendsto_eval_ae_ae
      (μ := fun _ : Fin (n + 1) => momentumMeasure) (i := 0)) (frequency_ae_pos hCE)
  intro f g hfg
  apply Lp.ext
  filter_upwards [sqrtCoordinateEnergy_ae hCE.le (n + 1) 0 f,
    sqrtCoordinateEnergy_ae hCE.le (n + 1) 0 g, hfirst] with k hf hg hp
  have he := congrArg (fun F : RawSector (n + 1) => F k) hfg
  dsimp only at he
  rw [hf, hg] at he
  have hne : (Real.sqrt (frequency CE (k 0)) : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (Real.sqrt_pos.mpr hp))
  have hi := congrArg (fun v : Polarization (n + 1) =>
    (Real.sqrt (frequency CE (k 0)) : ℂ)⁻¹ • v) he
  simpa only [smul_smul, inv_mul_cancel₀ hne, one_smul] using hi

theorem residual_factor {CE : ℝ} (hCE : 0 ≤ CE)
    (z : Sector 1) (q : ℝ) (ψ : Carrier) (n : ℕ) :
    residual hCE z q ψ n = sqrtCoordinateEnergy hCE (n + 1) 0
      ((Real.sqrt (n + 1) : ℂ) • (ψ (n + 1) : RawSector (n + 1)) +
        (q : ℂ) • insert n z (ψ n)) := by
  unfold residual
  rw [map_add, map_smul, map_smul, ← insert_sqrtOnePhoton]

theorem raw_balance_of_residual_zero {CE : ℝ}
    (hCE : 0 < CE) (z : Sector 1) (q : ℝ) (ψ : Carrier) (n : ℕ)
    (hres : residual hCE.le z q ψ n = 0) :
    (Real.sqrt (n + 1) : ℂ) • (ψ (n + 1) : RawSector (n + 1)) +
      (q : ℂ) • insert n z (ψ n) = 0 := by
  apply sqrtCoordinateEnergy_first_injective hCE n
  rw [map_zero, ← residual_factor]
  exact hres

theorem sector_balance_of_residual_zero {CE : ℝ}
    (hCE : 0 < CE) (z : Sector 1) (q : ℝ) (ψ : Carrier) (n : ℕ)
    (hres : residual hCE.le z q ψ n = 0) :
    ((n + 1 : ℕ) : ℂ) • ψ (n + 1) +
      (q : ℂ) • createSector n z (ψ n) = 0 := by
  have hr := raw_balance_of_residual_zero hCE z q ψ n hres
  have hs := congrArg (symmetrizer (n + 1)) hr
  rw [map_add, map_smul, map_smul, map_zero, symmetrizer_fixes (n + 1)
    (ψ (n + 1) : RawSector (n + 1)) (ψ (n + 1)).property.1] at hs
  have hp : (Real.sqrt (n + 1) : ℂ) • ψ (n + 1) +
      (q : ℂ) • physicalInsert n z (ψ n) = 0 := Subtype.ext hs
  have hmul := congrArg
    (fun v : Sector (n + 1) => (Real.sqrt (n + 1) : ℂ) • v) hp
  simp only [smul_add, smul_smul, smul_zero] at hmul
  have hsquare : (Real.sqrt (n + 1) : ℂ) * (Real.sqrt (n + 1) : ℂ) =
      ((n + 1 : ℕ) : ℂ) := by
    exact_mod_cast (Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ n + 1))
  rw [hsquare] at hmul
  have hc : (q : ℂ) • createSector n z (ψ n) =
      ((Real.sqrt (n + 1) : ℂ) * (q : ℂ)) • physicalInsert n z (ψ n) := by
    change (q : ℂ) • ((Real.sqrt (n + 1) : ℂ) • physicalInsert n z (ψ n)) = _
    rw [smul_smul, mul_comm]
  rw [← hc] at hmul
  exact hmul

theorem sector_recurrence_of_hamiltonian_eq_zero {CE : ℝ}
    (hCE : 0 < CE) (z : Sector 1) (q : ℝ)
    (ψ : (hamiltonian hCE.le z q).domain)
    (hψ : hamiltonian hCE.le z q ψ = 0) (n : ℕ) :
    (ψ : Carrier) (n + 1) = (-(q : ℂ) / ((n + 1 : ℕ) : ℂ)) •
      createSector n z ((ψ : Carrier) n) := by
  have hb := sector_balance_of_residual_zero hCE z q (ψ : Carrier) n
    (residual_eq_zero_of_hamiltonian_eq_zero hCE.le z q ψ hψ n)
  have hn : ((n + 1 : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (show n + 1 ≠ 0 by omega)
  have he : ((n + 1 : ℕ) : ℂ) • (ψ : Carrier) (n + 1) =
      -(q : ℂ) • createSector n z ((ψ : Carrier) n) := by
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_left hb
  calc
    (ψ : Carrier) (n + 1) = (((n + 1 : ℕ) : ℂ)⁻¹) •
        (((n + 1 : ℕ) : ℂ) • (ψ : Carrier) (n + 1)) := by
      rw [smul_smul, inv_mul_cancel₀ hn, one_smul]
    _ = (((n + 1 : ℕ) : ℂ)⁻¹) •
        (-(q : ℂ) • createSector n z ((ψ : Carrier) n)) := by rw [he]
    _ = (-(q : ℂ) / ((n + 1 : ℕ) : ℂ)) •
        createSector n z ((ψ : Carrier) n) := by
      rw [smul_smul, div_eq_mul_inv, mul_comm]

end
end RecognitionPhysics.Derivation.Foundation.NativePhotonCoherentResidual
