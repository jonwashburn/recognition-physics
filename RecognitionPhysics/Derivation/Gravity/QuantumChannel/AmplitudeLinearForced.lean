import Mathlib
import RecognitionPhysics.Derivation.Foundation.ComplexStructureForcing

/-!
# Phase and linearity

A complex-linear response invariant under every unit phase vanishes.
The argument can already use multiplication by minus one.
-/

namespace RecognitionPhysics.Derivation
namespace Gravity
namespace QuantumChannel
namespace AmplitudeLinearForced

abbrev Signal8 : Type :=
  RecognitionPhysics.Derivation.Foundation.ComplexStructureForcing.Signal8

def IsAmplitudeLinear (R : Signal8 → Signal8) : Prop :=
  ∃ L : Signal8 →ₗ[ℂ] Signal8, ∀ ψ : Signal8, R ψ = L ψ

def IsPhaseEquivariant (R : Signal8 → Signal8) : Prop :=
  ∀ (c : ℂ) (ψ : Signal8), R (c • ψ) = c • R ψ

def IsDensityOnly (R : Signal8 → Signal8) : Prop :=
  ∀ (c : ℂ), ‖c‖ = 1 → ∀ ψ : Signal8, R (c • ψ) = R ψ

theorem isPhaseEquivariant_of_isAmplitudeLinear
    {R : Signal8 → Signal8} (h : IsAmplitudeLinear R) :
    IsPhaseEquivariant R := by
  rcases h with ⟨L, hL⟩
  intro c ψ
  rw [hL (c • ψ), hL ψ, L.map_smul]

theorem eq_zero_of_isAmplitudeLinear_isDensityOnly
    {R : Signal8 → Signal8}
    (hLin : IsAmplitudeLinear R) (hDen : IsDensityOnly R)
    (ψ : Signal8) : R ψ = 0 := by
  have hPhase : IsPhaseEquivariant R :=
    isPhaseEquivariant_of_isAmplitudeLinear hLin
  have hcnorm : ‖((-1 : ℂ))‖ = 1 := by
    rw [norm_neg, norm_one]

  have hAmp : R ((-1 : ℂ) • ψ) = (-1 : ℂ) • R ψ := hPhase (-1) ψ

  have hDen' : R ((-1 : ℂ) • ψ) = R ψ := hDen (-1) hcnorm ψ

  have hEq : R ψ = - R ψ := by
    have h := hDen'.symm.trans hAmp
    rwa [neg_one_smul] at h

  have h2 : (2 : ℂ) • R ψ = 0 := by
    rw [two_smul]
    nth_rewrite 1 [hEq]
    exact neg_add_cancel _

  have h2ne : (2 : ℂ) ≠ 0 := by norm_num
  rcases smul_eq_zero.mp h2 with h | h
  · exact absurd h h2ne
  · exact h

theorem not_isDensityOnly_of_isAmplitudeLinear_of_ne_zero
    {R : Signal8 → Signal8}
    (hLin : IsAmplitudeLinear R)
    {ψ : Signal8} (hψ : R ψ ≠ 0) :
    ¬ IsDensityOnly R := by
  intro hDen
  exact hψ (eq_zero_of_isAmplitudeLinear_isDensityOnly hLin hDen ψ)

theorem not_exists_nontrivial_isAmplitudeLinear_and_isDensityOnly :
    ¬ ∃ (R : Signal8 → Signal8),
      IsAmplitudeLinear R ∧ IsDensityOnly R ∧ (∃ ψ : Signal8, R ψ ≠ 0) := by
  rintro ⟨R, hLin, hDen, ψ, hψ⟩
  exact hψ (eq_zero_of_isAmplitudeLinear_isDensityOnly hLin hDen ψ)

end AmplitudeLinearForced
end QuantumChannel
end Gravity
end RecognitionPhysics.Derivation
