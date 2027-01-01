import RecognitionPhysics.Derivation.Foundation.NativePhotonFreeField
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.NormNum

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonVacuum

open MeasureTheory
open NativePhotonDispersion NativePhotonMomentumMeasure NativePhotonFreeField
open scoped ENNReal

noncomputable section

def emptyMomentum : Fin 0 → Momentum := Fin.elim0

def emptyLabel : Fin 0 → Fin 3 := Fin.elim0

def vacuumAmplitude : Polarization 0 :=
  WithLp.toLp 2 (fun _ : Fin 0 → Fin 3 => (1 : ℂ))

theorem vacuumAmplitude_apply (p : Fin 0 → Fin 3) :
    vacuumAmplitude p = 1 := rfl

theorem vacuumAmplitude_norm : ‖vacuumAmplitude‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [vacuumAmplitude, Fintype.card_fun]

def vacuumSector : RawSector 0 :=
  (memLp_const (μ := sectorMeasure 0) (p := 2) vacuumAmplitude).toLp
    (fun _ => vacuumAmplitude)

theorem vacuumSector_ae :
    vacuumSector =ᵐ[sectorMeasure 0] fun _ => vacuumAmplitude :=
  (memLp_const (μ := sectorMeasure 0) (p := 2) vacuumAmplitude).coeFn_toLp

theorem vacuumSector_norm : ‖vacuumSector‖ = 1 := by
  rw [vacuumSector, Lp.norm_toLp,
    eLpNorm_const' vacuumAmplitude (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by simp : (2 : ℝ≥0∞) ≠ ∞)]
  simp [← ofReal_norm_eq_enorm, vacuumAmplitude_norm]

def vacuum : RawCarrier := lp.single 2 0 vacuumSector

theorem vacuum_zero : vacuum 0 = vacuumSector :=
  lp.single_apply_self 2 0 vacuumSector

theorem vacuum_succ (n : ℕ) : vacuum (n + 1) = 0 :=
  lp.single_apply_ne 2 0 vacuumSector (Nat.succ_ne_zero n)

theorem vacuum_norm : ‖vacuum‖ = 1 := by
  rw [vacuum, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
  exact vacuumSector_norm

theorem vacuum_ne_zero : vacuum ≠ 0 := by
  intro h
  have hn := vacuum_norm
  rw [h, norm_zero] at hn
  exact zero_ne_one hn

theorem zeroSector_eq_smul (f : RawSector 0) :
    ∃ c : ℂ, f = c • vacuumSector := by
  let c : ℂ := f emptyMomentum emptyLabel
  refine ⟨c, ?_⟩
  apply Lp.ext
  filter_upwards [Lp.coeFn_smul c vacuumSector, vacuumSector_ae] with k hs hv
  rw [hs, Pi.smul_apply, hv]
  have hk : k = emptyMomentum := Subsingleton.elim _ _
  rw [hk]
  ext p
  change f emptyMomentum p = f emptyMomentum emptyLabel * (1 : ℂ)
  have hp : p = emptyLabel := Subsingleton.elim _ _
  rw [hp, mul_one]

theorem sectorOperator_zero {CE : ℝ} (hCE : 0 ≤ CE) (f : RawSector 0) :
    sectorOperator hCE 0 f = 0 := by
  apply Lp.ext
  filter_upwards [sectorOperator_ae hCE 0 f,
    Lp.coeFn_zero (Polarization 0) 2 (sectorMeasure 0)] with k hf hz
  calc
    sectorOperator hCE 0 f k = 0 := by
      simpa [sectorEnergy] using hf
    _ = (0 : RawSector 0) k := hz.symm

theorem vacuum_mem_domain {CE : ℝ} (hCE : 0 ≤ CE) :
    vacuum ∈ (freeOperator hCE).domain :=
  RecognitionPhysics.Foundation.NativePhotonSectorOperator.single_mem_maximalDomain
    (sectorOperator hCE) 0 vacuumSector

def domainVacuum {CE : ℝ} (hCE : 0 ≤ CE) : (freeOperator hCE).domain :=
  ⟨vacuum, vacuum_mem_domain hCE⟩

theorem freeOperator_vacuum {CE : ℝ} (hCE : 0 ≤ CE) :
    freeOperator hCE (domainVacuum hCE) = 0 := by
  change RecognitionPhysics.Foundation.NativePhotonSectorOperator.operator (sectorOperator hCE)
      ⟨lp.single 2 0 vacuumSector, _⟩ = 0
  rw [RecognitionPhysics.Foundation.NativePhotonSectorOperator.operator_single, sectorOperator_zero hCE vacuumSector]
  exact lp.single_zero 2 0

theorem smul_vacuum_mem_domain {CE : ℝ} (hCE : 0 ≤ CE) (c : ℂ) :
    c • vacuum ∈ (freeOperator hCE).domain :=
  (freeOperator hCE).domain.smul_mem c (vacuum_mem_domain hCE)

theorem freeOperator_eq_zero_of_eq_smul {CE : ℝ} (hCE : 0 ≤ CE)
    (ψ : (freeOperator hCE).domain) (c : ℂ)
    (hψ : (ψ : RawCarrier) = c • vacuum) : freeOperator hCE ψ = 0 := by
  apply lp.ext
  funext n
  change sectorOperator hCE n ((ψ : RawCarrier) n) = 0
  rw [hψ]
  cases n with
  | zero => exact sectorOperator_zero hCE _
  | succ n =>
      simp only [lp.coeFn_smul, Pi.smul_apply, vacuum_succ, smul_zero, map_zero]

theorem freeOperator_kernel_iff {CE : ℝ} (hCE : 0 < CE)
    (ψ : (freeOperator hCE.le).domain) :
    freeOperator hCE.le ψ = 0 ↔ ∃ c : ℂ, (ψ : RawCarrier) = c • vacuum := by
  constructor
  · intro hψ
    obtain ⟨c, hc⟩ := zeroSector_eq_smul ((ψ : RawCarrier) 0)
    refine ⟨c, ?_⟩
    apply lp.ext
    funext n
    cases n with
    | zero => simpa only [lp.coeFn_smul, Pi.smul_apply, vacuum_zero] using hc
    | succ n =>
        rw [freeOperator_kernel_succ hCE ψ hψ n]
        simp only [lp.coeFn_smul, Pi.smul_apply, vacuum_succ, smul_zero]
  · rintro ⟨c, hc⟩
    exact freeOperator_eq_zero_of_eq_smul hCE.le ψ c hc

def freeKernel {CE : ℝ} (hCE : 0 ≤ CE) : Submodule ℂ RawCarrier :=
  (LinearMap.ker (freeOperator hCE).toFun).map (freeOperator hCE).domain.subtype

theorem freeKernel_eq_span {CE : ℝ} (hCE : 0 < CE) :
    freeKernel hCE.le = Submodule.span ℂ {vacuum} := by
  apply Submodule.ext
  intro ψ
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨φ, hφ, hφψ⟩
    change freeOperator hCE.le φ = 0 at hφ
    obtain ⟨c, hc⟩ := (freeOperator_kernel_iff hCE φ).mp hφ
    exact ⟨c, hc.symm.trans hφψ⟩
  · rintro ⟨c, hc⟩
    refine ⟨⟨c • vacuum, smul_vacuum_mem_domain hCE.le c⟩, ?_, hc⟩
    change freeOperator hCE.le ⟨c • vacuum, smul_vacuum_mem_domain hCE.le c⟩ = 0
    exact freeOperator_eq_zero_of_eq_smul hCE.le _ c rfl

theorem normalized_kernel_eq_smul {CE : ℝ} (hCE : 0 < CE)
    (ψ : (freeOperator hCE.le).domain) (hψ : freeOperator hCE.le ψ = 0)
    (hnorm : ‖(ψ : RawCarrier)‖ = 1) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ (ψ : RawCarrier) = c • vacuum := by
  obtain ⟨c, hc⟩ := (freeOperator_kernel_iff hCE ψ).mp hψ
  refine ⟨c, ?_, hc⟩
  rw [hc, norm_smul, vacuum_norm, mul_one] at hnorm
  exact hnorm

end
end RecognitionPhysics.Derivation.Foundation.NativePhotonVacuum
