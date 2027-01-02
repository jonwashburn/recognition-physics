import RecognitionPhysics.Derivation.Constants.AnchorIndependence
import RecognitionPhysics.Derivation.Constants.SharedAnchorIntervals

/-! With the speed conversion fixed, each positive interval reading gives a
convex strip in two logarithmic coordinates. A finite family's incompatibility
already occurs among at most three rows. -/

noncomputable section

namespace RecognitionPhysics.Derivation.Constants.JointCalibration

open RSNativeUnits NormalizationCalibration NativeScaleCompatibility

open Dimensions CalibrationInvariants AnchorIndependence CalibrationIdentification

structure Reading where
  dim : Dimension
  coeff : ℝ
  pos : 0 < coeff
  band : Band

def passes (X : Reading) (a : ExternalCalibration) : Prop :=
  X.band.Accepts (X.coeff * factor X.dim a)

def logRow (X : Reading) (p : ℝ × ℝ) : ℝ :=
  Real.log X.coeff + (offset X.dim + AnchorIndependence.slope X.dim * p.1 + weight X.dim * p.2)

def strip (X : Reading) : Set (ℝ × ℝ) :=
  {p | Real.log X.band.lo ≤ logRow X p ∧ logRow X p ≤ Real.log X.band.hi}

def logPoint (a : ExternalCalibration) : ℝ × ℝ :=
  (Real.log a.seconds_per_tick, Real.log a.joules_per_coh)

theorem passes_iff (X : Reading) (a : ExternalCalibration) :
    passes X a ↔ logPoint a ∈ strip X := by
  have hf := factor_pos X.dim a
  have hp := mul_pos X.pos hf
  have hu := X.band.pos.trans_le X.band.ordered
  unfold passes Band.Accepts
  rw [← Real.log_le_log_iff X.band.pos hp, ← Real.log_le_log_iff hp hu,
    Real.log_mul (ne_of_gt X.pos) (ne_of_gt hf), log_factor]
  rfl

theorem convex_strip (X : Reading) : Convex ℝ (strip X) := by
  intro p hp q hq a b ha hb hab
  obtain ⟨hl, hu⟩ := hp
  obtain ⟨gl, gu⟩ := hq
  have he : logRow X (a • p + b • q) = a * logRow X p + b * logRow X q := by
    rw [show b = 1 - a by linarith]
    simp only [logRow, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  constructor
  · rw [he]
    calc
      _ = a * Real.log X.band.lo + b * Real.log X.band.lo := by rw [← add_mul, hab, one_mul]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hl ha) (mul_le_mul_of_nonneg_left gl hb)
  · rw [he]
    calc
      _ ≤ a * Real.log X.band.hi + b * Real.log X.band.hi :=
        add_le_add (mul_le_mul_of_nonneg_left hu ha) (mul_le_mul_of_nonneg_left gu hb)
      _ = _ := by rw [← add_mul, hab, one_mul]

theorem common_iff {ι : Type*} (X : ι → Reading) (s : Finset ι) :
    (∃ a, ∀ i ∈ s, passes (X i) a) ↔ (⋂ i ∈ s, strip (X i)).Nonempty := by
  constructor
  · rintro ⟨a, h⟩
    exact ⟨logPoint a, Set.mem_iInter.mpr fun i => Set.mem_iInter.mpr fun hi =>
      (passes_iff _ _).mp (h i hi)⟩
  · rintro ⟨p, hp⟩
    refine ⟨logCalibration p.1 p.2, fun i hi => (passes_iff _ _).mpr ?_⟩
    have h : logPoint (logCalibration p.1 p.2) = p := by
      simp [logPoint, logCalibration, calibrated]
    rw [h]
    exact Set.mem_iInter.mp (Set.mem_iInter.mp hp i) hi

theorem finite_iff {ι : Type*} (X : ι → Reading) (s : Finset ι) :
    (∃ a, ∀ i ∈ s, passes (X i) a) ↔
    ∀ I ⊆ s, I.card ≤ 3 → ∃ a, ∀ i ∈ I, passes (X i) a := by
  constructor
  · rintro ⟨a, h⟩ I hs _
    exact ⟨a, fun i hi => h i (hs hi)⟩
  · intro h
    apply (common_iff X s).mpr
    apply Convex.helly_theorem' (𝕜 := ℝ) (F := fun i => strip (X i)) (s := s)
    · exact fun i _ => convex_strip (X i)
    · intro I hs hc
      have hd : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
      rw [hd] at hc
      exact (common_iff X I).mp (h I hs hc)


end RecognitionPhysics.Derivation.Constants.JointCalibration

end
