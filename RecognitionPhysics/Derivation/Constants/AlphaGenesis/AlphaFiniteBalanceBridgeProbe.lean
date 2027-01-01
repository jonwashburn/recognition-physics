import RecognitionPhysics.Derivation.Constants.AlphaGenesis.FiniteBalanceSolvability
import RecognitionPhysics.Derivation.Constants.AlphaGenesis.CouplingStrengthGenesis

namespace RecognitionPhysics.Derivation.Constants.AlphaGenesis.AlphaFiniteBalanceBridgeProbe

noncomputable section
open RecognitionPhysics.Derivation.Constants.AlphaGenesis.FiniteBalanceKernel
open RecognitionPhysics.Derivation.Constants.AlphaGenesis.FiniteBalanceSolvability
open CouplingNormalizationOrbit CouplingStrengthGenesis

variable {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]

def vacuumExitRate (d : Data (S := S)) (vac : S) : ℝ :=
  1 - transition d vac vac

def immediateReturnRate (d : Data (S := S)) (vac e : S) : ℝ :=
  transition d vac e * transition d e vac

theorem vacuumExitRate_eq_balanceHold (d : Data (S := S)) (vac : S) :
    vacuumExitRate d vac = 1 - d.g vac ^ 2 / d.w vac := by
  simp [vacuumExitRate, transition, augmented, d.adj_diag_zero, identity]
  ring

theorem reverseRate_of_weightRatio (d : Data (S := S)) (vac e : S)
    (r : ℝ) (hweight : d.w vac = r * d.w e)
    (hisotropic : transition d vac e = vacuumExitRate d vac / 6) :
    transition d e vac = r * vacuumExitRate d vac / 6 := by
  have hbal := transition_detailed_balance d vac e
  rw [hweight, hisotropic] at hbal
  have h : transition d e vac =
      (r * d.w e * (vacuumExitRate d vac / 6)) / d.w e := by
    apply (eq_div_iff (d.w_pos e).ne').2
    nlinarith [hbal]
  rw [h]
  field_simp [(d.w_pos e).ne']

theorem immediateReturnRate_eq_ratio_square (d : Data (S := S))
    (vac e : S) (r : ℝ)
    (hweight : d.w vac = r * d.w e)
    (hisotropic : transition d vac e = vacuumExitRate d vac / 6) :
    immediateReturnRate d vac e = r * vacuumExitRate d vac ^ 2 / 36 := by
  rw [immediateReturnRate, hisotropic,
    reverseRate_of_weightRatio d vac e r hweight hisotropic]
  ring

theorem immediateReturnRate_phi (d : Data (S := S)) (vac e : S)
    (hweight : d.w vac = Constants.phi * d.w e)
    (hisotropic : transition d vac e = vacuumExitRate d vac / 6) :
    immediateReturnRate d vac e =
      Constants.phi * vacuumExitRate d vac ^ 2 / 36 :=
  immediateReturnRate_eq_ratio_square d vac e Constants.phi hweight hisotropic

def FiniteOnly (C : Data (S := S) → Prop)
    (d : Data (S := S)) (_p : GaugeMatterParams) : Prop := C d

theorem finiteOnly_admits_distinct_strengths
    (C : Data (S := S) → Prop) (d : Data (S := S)) (hC : C d) :
    ∃ p p' : GaugeMatterParams,
      FiniteOnly C d p ∧ FiniteOnly C d p' ∧
      physicalStrength p ≠ physicalStrength p' := by
  let p := diagonalParams posOne
  refine ⟨p, matterChargeRescale posTwo p, hC, hC, ?_⟩
  exact (matterChargeRescale_posTwo_changes_strength p).symm

def GaugeStrengthBridgeSpec (B : Data (S := S) → GaugeMatterParams → Prop) : Prop :=
  (∀ d, ∃ p, B d p) ∧
  (∀ d p p', B d p → B d p' →
    physicalStrength p = physicalStrength p')

def RationalizedAlphaAtZero (p : GaugeMatterParams) (alphaZero : ℝ) : Prop :=
  physicalStrength p = 4 * Real.pi * alphaZero

end
end RecognitionPhysics.Derivation.Constants.AlphaGenesis.AlphaFiniteBalanceBridgeProbe
