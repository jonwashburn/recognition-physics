import Mathlib

namespace RecognitionPhysics.Ethics.VirtueComposition

noncomputable section

structure VirtueEffect where
  sigma_change : ℝ
  jbar_multiplier : ℝ
  gap_multiplier : ℝ
  jbar_mult_pos : jbar_multiplier > 0
  gap_mult_pos : gap_multiplier > 0

def preservesSigma (v : VirtueEffect) : Prop := v.sigma_change = 0

def compose (v₁ v₂ : VirtueEffect) : VirtueEffect :=
  { sigma_change := v₁.sigma_change + v₂.sigma_change
    jbar_multiplier := v₁.jbar_multiplier * v₂.jbar_multiplier
    gap_multiplier := v₁.gap_multiplier * v₂.gap_multiplier
    jbar_mult_pos := mul_pos v₁.jbar_mult_pos v₂.jbar_mult_pos
    gap_mult_pos := mul_pos v₁.gap_mult_pos v₂.gap_mult_pos }

def loveEffect : VirtueEffect :=
  { sigma_change := 0, jbar_multiplier := 0.8, gap_multiplier := 1.5,
    jbar_mult_pos := by norm_num, gap_mult_pos := by norm_num }

def justiceEffect : VirtueEffect :=
  { sigma_change := 0, jbar_multiplier := 1.0, gap_multiplier := 1.1,
    jbar_mult_pos := by norm_num, gap_mult_pos := by norm_num }

theorem composed_virtues_preserve_sigma
    (v₁ v₂ : VirtueEffect)
    (h₁ : preservesSigma v₁) (h₂ : preservesSigma v₂) :
    preservesSigma (compose v₁ v₂) := by
  unfold preservesSigma compose at *
  simp [h₁, h₂]

theorem love_composed_with_justice :
    preservesSigma (compose loveEffect justiceEffect) := by
  unfold preservesSigma compose loveEffect justiceEffect
  norm_num

theorem virtue_composition_associative
    (v₁ v₂ v₃ : VirtueEffect) :
    compose (compose v₁ v₂) v₃ = compose v₁ (compose v₂ v₃) := by
  cases v₁; cases v₂; cases v₃
  unfold compose
  congr 1
  · simp [add_assoc]
  · simp [mul_assoc]
  · simp [mul_assoc]

end

end RecognitionPhysics.Ethics.VirtueComposition
