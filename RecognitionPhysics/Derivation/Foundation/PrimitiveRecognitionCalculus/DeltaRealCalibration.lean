import Mathlib
import RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus.PRCCalibrationTarget

namespace RecognitionPhysics.Derivation
namespace Foundation
namespace PrimitiveRecognitionCalculus
namespace DeltaRealCalibration

noncomputable def oneActCurvature (c : ℝ) : ℝ :=
  deriv (deriv (fun t => Real.cosh (c * t) - 1)) 0

theorem oneActCurvature_eq (c : ℝ) : oneActCurvature c = c ^ 2 :=
  Calibration.logCurvature c

theorem unit_forced_by_one_act {c : ℝ} (hc : 0 < c) :
    oneActCurvature c = 1 ↔ c = 1 := by
  unfold oneActCurvature
  exact Calibration.curvature_one_iff_J hc

theorem discrete_does_not_force_unit :
    (∀ c d : ℝ, 0 < c → 0 < d →
        (fun t => Real.cosh (c * t) - 1) = (fun t => Real.cosh (d * t) - 1) → c = d)
      ∧ (∀ c d : ℝ, 0 < c → 0 < d →
          ∃ μ : ℝ, 0 < μ ∧
            (fun t => Real.cosh (c * (μ * t)) - 1) = (fun t => Real.cosh (d * t) - 1)) :=
  Calibration.cost_freedom_is_one_real_torsor

theorem calibration_is_one_continuum_act :
    (∀ c : ℝ, oneActCurvature c = c ^ 2)
      ∧ (∀ c : ℝ, 0 < c → (oneActCurvature c = 1 ↔ c = 1))
      ∧ (∀ c d : ℝ, 0 < c → 0 < d →
          (fun t => Real.cosh (c * t) - 1) = (fun t => Real.cosh (d * t) - 1) → c = d) :=
  ⟨oneActCurvature_eq, fun _ hc => unit_forced_by_one_act hc,
    fun _ _ hc hd h => (Calibration.clog_inj hc hd h)⟩

structure NormalizedOneActInterface where
  unit : ℝ
  positive : 0 < unit
  curvature_unit : oneActCurvature unit = 1

theorem normalized_interface_forces_J (I : NormalizedOneActInterface) :
    I.unit = 1 :=
  (unit_forced_by_one_act I.positive).mp I.curvature_unit

theorem calibration_datum_necessary_and_sufficient {c : ℝ} (hc : 0 < c) :
    c = 1 ↔ oneActCurvature c = 1 := by
  exact (unit_forced_by_one_act hc).symm

def canonicalInterface : NormalizedOneActInterface where
  unit := 1
  positive := by norm_num
  curvature_unit := by
    rw [oneActCurvature_eq]
    norm_num

theorem calibration_gap_closed_by_normalized_interface :
    (∀ I : NormalizedOneActInterface, I.unit = 1)
      ∧ (∀ c : ℝ, 0 < c → (c = 1 ↔ oneActCurvature c = 1))
      ∧ (∃ I : NormalizedOneActInterface, I.unit = 1)
      ∧ (∀ c d : ℝ, 0 < c → 0 < d →
          (fun t => Real.cosh (c * t) - 1) = (fun t => Real.cosh (d * t) - 1) → c = d) :=
  ⟨normalized_interface_forces_J, fun _ hc => calibration_datum_necessary_and_sufficient hc,
    ⟨canonicalInterface, rfl⟩, fun _ _ hc hd h => Calibration.clog_inj hc hd h⟩

end DeltaRealCalibration
end PrimitiveRecognitionCalculus
end Foundation
end RecognitionPhysics.Derivation
