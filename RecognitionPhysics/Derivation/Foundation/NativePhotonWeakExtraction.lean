import RecognitionPhysics.Derivation.Foundation.NativePhotonWeakGround
import RecognitionPhysics.Derivation.Foundation.NativePhotonCoupledOperator
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Topology.Algebra.Module.Basic

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonWeakExtraction

open Filter TopologicalSpace
open RecognitionPhysics.Foundation.NativePhotonSectorOperator NativePhotonPhysicalField
open NativePhotonWeakGround NativePhotonCoupledOperator
open scoped Topology ENNReal InnerProductSpace

noncomputable section

section SeparableHilbert

variable {E : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable [SeparableSpace E]

theorem exists_weakInner_subsequence
    (u : ℕ → E) (R : ℝ) (hBound : ∀ n, ‖u n‖ ≤ R) :
    ∃ x : E, ‖x‖ ≤ R ∧ ∃ σ : ℕ → ℕ,
      StrictMono σ ∧ WeakInnerTendsto atTop (fun n => u (σ n)) x := by
  let f : ℕ → WeakDual ℂ E :=
    fun n => StrongDual.toWeakDual (InnerProductSpace.toDual ℂ E (u n))
  have hMem : ∀ n, f n ∈ WeakDual.toStrongDual ⁻¹'
      Metric.closedBall (0 : StrongDual ℂ E) R := by
    intro n
    change dist (WeakDual.toStrongDual (f n)) 0 ≤ R
    rw [dist_zero_right]
    change ‖InnerProductSpace.toDual ℂ E (u n)‖ ≤ R
    rw [(InnerProductSpace.toDual ℂ E).norm_map]
    exact hBound n
  obtain ⟨ell, hEll, σ, hσ, hConv⟩ :=
    (WeakDual.isSeqCompact_closedBall ℂ E (0 : StrongDual ℂ E) R) hMem
  let x : E := (InnerProductSpace.toDual ℂ E).symm (WeakDual.toStrongDual ell)
  have hNorm : ‖x‖ ≤ R := by
    have hEllNorm : ‖WeakDual.toStrongDual ell‖ ≤ R := by
      change dist (WeakDual.toStrongDual ell) 0 ≤ R at hEll
      simpa only [dist_zero_right] using hEll
    calc
      ‖x‖ = ‖WeakDual.toStrongDual ell‖ :=
        (InnerProductSpace.toDual ℂ E).symm.norm_map _
      _ ≤ R := hEllNorm
  refine ⟨x, hNorm, σ, hσ, ?_⟩
  intro v
  have hEval : Tendsto (fun n => inner ℂ (u (σ n)) v) atTop
      (𝓝 (ell v)) := by
    exact ((WeakDual.eval_continuous v).tendsto ell).comp hConv
  have hx : inner ℂ x v = ell v := by
    change inner ℂ
      ((InnerProductSpace.toDual ℂ E).symm (WeakDual.toStrongDual ell)) v = ell v
    rw [InnerProductSpace.toDual_symm_apply]
    rfl
  rw [← hx] at hEval
  have hConj := (Complex.continuous_conj.tendsto (inner ℂ x v)).comp hEval
  simpa only [Function.comp_def, inner_conj_symm] using hConj

theorem exists_nonzero_weakInner_subsequence_of_anchor
    (u : ℕ → E) (R : ℝ) (hBound : ∀ n, ‖u n‖ ≤ R)
    (v : E) (δ : ℝ) (hδ : 0 < δ)
    (hAnchor : ∀ n, δ ≤ ‖inner ℂ v (u n)‖ ^ 2) :
    ∃ x : E, ‖x‖ ≤ R ∧ x ≠ 0 ∧ ∃ σ : ℕ → ℕ,
      StrictMono σ ∧ WeakInnerTendsto atTop (fun n => u (σ n)) x := by
  obtain ⟨x, hx, σ, hσ, hWeak⟩ := exists_weakInner_subsequence u R hBound
  refine ⟨x, hx, ?_, σ, hσ, hWeak⟩
  exact ne_zero_of_overlap_norm_sq_lower_bound hWeak v δ hδ
    (Eventually.of_forall fun n => hAnchor (σ n))

theorem exists_nonzero_eigenvector_of_bounded_residual
    (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A) (e : ℝ)
    (u : ℕ → A.domain) (R : ℝ) (hBound : ∀ n, ‖(u n : E)‖ ≤ R)
    (hResidual : Tendsto
      (fun n => ‖A (u n) - (e : ℂ) • (u n : E)‖) atTop (𝓝 0))
    (v : E) (δ : ℝ) (hδ : 0 < δ)
    (hAnchor : ∀ᶠ n in atTop, δ ≤ ‖inner ℂ v (u n : E)‖ ^ 2) :
    ∃ x : E, x ≠ 0 ∧ ∃ hx : x ∈ A.domain,
      A ⟨x, hx⟩ = (e : ℂ) • x := by
  obtain ⟨x, _, σ, hσ, hWeak⟩ :=
    exists_weakInner_subsequence (fun n => (u n : E)) R hBound
  obtain ⟨hx, hValue, hne⟩ := nonzero_weak_approx_eigenvector_of_anchor
    A hA e (fun n => u (σ n)) x hWeak
    (hResidual.comp hσ.tendsto_atTop) v δ hδ
    (hσ.tendsto_atTop.eventually hAnchor)
  exact ⟨x, hne, hx, hValue⟩

end SeparableHilbert

section CountableSectors

variable {H : ℕ → Type*}
variable [∀ n, NormedAddCommGroup (H n)]
variable [∀ n, InnerProductSpace ℂ (H n)] [∀ n, CompleteSpace (H n)]
variable [∀ n, SeparableSpace (H n)]

theorem fockHilbert_separableSpace : SeparableSpace (FockHilbert H) := by
  have hSingles : IsSeparable
      (Set.range fun v : Sigma H => lp.single 2 v.1 v.2) := by
    rw [Set.range_sigma_eq_iUnion_range]
    apply IsSeparable.iUnion
    intro n
    exact isSeparable_range (lp.isometry_single (E := H) (p := 2) n).continuous
  have hSpan : IsSeparable (finiteSectorCore (H := H) : Set (FockHilbert H)) :=
    hSingles.span (R := ℂ)
  exact (finiteSectorCore_dense (H := H)).isSeparable_iff.mp hSpan

end CountableSectors

section ActualCarrier

open MeasureTheory NativePhotonFreeField NativePhotonMomentumMeasure

local instance finiteExponent : Fact ((2 : ℝ≥0∞) ≠ ∞) :=
  ⟨ENNReal.ofNat_ne_top⟩

theorem sectorMeasurableSpace_countablyGenerated (n : ℕ) :
    MeasurableSpace.CountablyGenerated (Fin n → NativePhotonDispersion.Momentum) := by
  infer_instance

theorem sectorMeasure_isSeparable (n : ℕ) :
    MeasureTheory.IsSeparable (sectorMeasure n) := by
  letI := sectorMeasurableSpace_countablyGenerated n
  infer_instance

instance rawSector_secondCountable (n : ℕ) : SecondCountableTopology (RawSector n) := by
  letI := sectorMeasure_isSeparable n
  change SecondCountableTopology (MeasureTheory.Lp (Polarization n) 2 (sectorMeasure n))
  infer_instance

instance physicalSector_secondCountable (n : ℕ) : SecondCountableTopology (Sector n) := by
  change SecondCountableTopology (physicalSubmodule n)
  infer_instance

instance physicalSector_separable (n : ℕ) : SeparableSpace (Sector n) := by
  infer_instance

instance physicalCarrier_separable : SeparableSpace Carrier :=
  fockHilbert_separableSpace (H := Sector)

instance physicalCarrier_secondCountable : SecondCountableTopology Carrier :=
  UniformSpace.secondCountable_of_separable Carrier

local instance : NormedSpace ℂ Carrier := inferInstance

theorem carrier_exists_weakInner_subsequence
    (u : ℕ → Carrier) (R : ℝ) (hBound : ∀ n, ‖u n‖ ≤ R) :
    ∃ x : Carrier, ‖x‖ ≤ R ∧ ∃ σ : ℕ → ℕ,
      StrictMono σ ∧ WeakInnerTendsto atTop (fun n => u (σ n)) x :=
  exists_weakInner_subsequence u R hBound

instance coupledCarrier_secondCountable (ι : Type*) [Fintype ι] :
    SecondCountableTopology (CoupledCarrier ι) := by
  change SecondCountableTopology (PiLp 2 (fun _ : ι => Carrier))
  infer_instance

instance coupledCarrier_separable (ι : Type*) [Fintype ι] :
    SeparableSpace (CoupledCarrier ι) := by
  infer_instance

theorem coupledCarrier_exists_weakInner_subsequence
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : ℕ → CoupledCarrier ι) (R : ℝ) (hBound : ∀ n, ‖u n‖ ≤ R) :
    ∃ x : CoupledCarrier ι, ‖x‖ ≤ R ∧ ∃ σ : ℕ → ℕ,
      StrictMono σ ∧ WeakInnerTendsto atTop (fun n => u (σ n)) x := by
  letI : NormedSpace ℂ (CoupledCarrier ι) := inferInstance
  exact exists_weakInner_subsequence u R hBound

theorem coupledCarrier_exists_nonzero_weakInner_subsequence
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : ℕ → CoupledCarrier ι) (R : ℝ) (hBound : ∀ n, ‖u n‖ ≤ R)
    (v : CoupledCarrier ι) (δ : ℝ) (hδ : 0 < δ)
    (hAnchor : ∀ n, δ ≤ ‖inner ℂ v (u n)‖ ^ 2) :
    ∃ x : CoupledCarrier ι, ‖x‖ ≤ R ∧ x ≠ 0 ∧ ∃ σ : ℕ → ℕ,
      StrictMono σ ∧ WeakInnerTendsto atTop (fun n => u (σ n)) x := by
  letI : NormedSpace ℂ (CoupledCarrier ι) := inferInstance
  exact exists_nonzero_weakInner_subsequence_of_anchor u R hBound v δ hδ hAnchor

end ActualCarrier

end

end RecognitionPhysics.Derivation.Foundation.NativePhotonWeakExtraction
