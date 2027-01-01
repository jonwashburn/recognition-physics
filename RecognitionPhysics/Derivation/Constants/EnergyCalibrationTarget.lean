import RecognitionPhysics.Derivation.Cost
import RecognitionPhysics.Derivation.Constants.RSNativeUnits

namespace RecognitionPhysics.Derivation.Constants.EnergyCalibrationTarget

open RSNativeUnits

noncomputable section
set_option autoImplicit false

def CostIsEnergyTarget {Ev : Type*} (ratio : Ev → ℝ) (energy : Ev → Energy) : Prop :=
  ∀ e, 0 < ratio e ∧ energy e = Cost.Jcost (ratio e)

theorem joules_of_costIsEnergy {Ev : Type*} {ratio : Ev → ℝ} {energy : Ev → Energy}
    (h : CostIsEnergyTarget ratio energy) (cal : ExternalCalibration) (e : Ev) :
    to_joules cal (energy e) = Cost.Jcost (ratio e) * cal.joules_per_coh := by
  rw [to_joules, (h e).2]

theorem rawEnergy_of_costIsEnergy {Ev : Type*} {ratio : Ev → ℝ} {energy : Ev → Energy}
    (h : CostIsEnergyTarget ratio energy) (e : Ev) :
    energy_raw (energy e) = Cost.Jcost (ratio e) * E_coh := by
  rw [energy_raw, cohQuantum, (h e).2]

theorem joules_need_calibration {Ev : Type*} {ratio : Ev → ℝ} {energy : Ev → Energy}
    (h : CostIsEnergyTarget ratio energy) (cal₁ cal₂ : ExternalCalibration)
    (hcal : cal₁.joules_per_coh ≠ cal₂.joules_per_coh) (e : Ev) (he : ratio e ≠ 1) :
    to_joules cal₁ (energy e) ≠ to_joules cal₂ (energy e) := by
  rw [joules_of_costIsEnergy h, joules_of_costIsEnergy h]
  intro heq
  have hJ : 0 < Cost.Jcost (ratio e) := Cost.Jcost_pos_of_ne_one _ (h e).1 he
  exact hcal (mul_left_cancel₀ hJ.ne' heq)

theorem costIsEnergy_nonvacuous :
    CostIsEnergyTarget (fun (_ : Unit) => (2 : ℝ)) (fun _ => Cost.Jcost 2) ∧
      ¬ CostIsEnergyTarget (fun (_ : Unit) => (1 : ℝ)) (fun _ => 1) := by
  refine ⟨fun _ => ⟨by norm_num, rfl⟩, fun h => ?_⟩
  have h1 : (1 : ℝ) = Cost.Jcost 1 := (h ()).2
  rw [Cost.Jcost_unit0] at h1
  norm_num at h1

end

end RecognitionPhysics.Derivation.Constants.EnergyCalibrationTarget
