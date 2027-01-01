import Mathlib
import RecognitionPhysics.Derivation.Cost
import RecognitionPhysics.Derivation.Foundation.DAlembert.Counterexamples
import RecognitionPhysics.Derivation.Foundation.DAlembert.NecessityGates

namespace RecognitionPhysics.Derivation
namespace Foundation
namespace DAlembert
namespace EntanglementGate

open Real Cost

def IsSeparable (P : ℝ → ℝ → ℝ) : Prop :=
  ∃ α β : ℝ → ℝ, ∀ u v, P u v = α u + β v

def IsEntangling (P : ℝ → ℝ → ℝ) : Prop :=
  ∃ u₀ v₀ u₁ v₁ : ℝ, P u₁ v₁ - P u₁ v₀ - P u₀ v₁ + P u₀ v₀ ≠ 0

noncomputable def crossDeriv (P : ℝ → ℝ → ℝ) (u v : ℝ) : ℝ :=
  deriv (fun u' => deriv (fun v' => P u' v') v) u

def Padd (u v : ℝ) : ℝ := 2 * u + 2 * v

theorem Padd_separable : IsSeparable Padd := by
  use fun u => 2 * u, fun v => 2 * v
  intro u v
  rfl

theorem Padd_mixed_diff_zero : ∀ u₀ v₀ u₁ v₁ : ℝ,
    Padd u₁ v₁ - Padd u₁ v₀ - Padd u₀ v₁ + Padd u₀ v₀ = 0 := by
  intro u₀ v₀ u₁ v₁
  simp only [Padd]
  ring

theorem Padd_not_entangling : ¬ IsEntangling Padd := by
  intro ⟨u₀, v₀, u₁, v₁, h⟩
  exact h (Padd_mixed_diff_zero u₀ v₀ u₁ v₁)

def Prcl (u v : ℝ) : ℝ := 2 * u * v + 2 * u + 2 * v

theorem Prcl_mixed_diff : ∀ u₀ v₀ u₁ v₁ : ℝ,
    Prcl u₁ v₁ - Prcl u₁ v₀ - Prcl u₀ v₁ + Prcl u₀ v₀ = 2 * (u₁ - u₀) * (v₁ - v₀) := by
  intro u₀ v₀ u₁ v₁
  simp only [Prcl]
  ring

theorem Prcl_entangling : IsEntangling Prcl := by
  use 0, 0, 1, 1
  rw [Prcl_mixed_diff]
  norm_num

theorem Prcl_not_separable : ¬ IsSeparable Prcl := by
  intro ⟨α, β, h⟩

  have hsep : Prcl 1 1 - Prcl 1 0 - Prcl 0 1 + Prcl 0 0 = 0 := by
    calc Prcl 1 1 - Prcl 1 0 - Prcl 0 1 + Prcl 0 0
        = (α 1 + β 1) - (α 1 + β 0) - (α 0 + β 1) + (α 0 + β 0) := by
          simp only [h 1 1, h 1 0, h 0 1, h 0 0]
      _ = 0 := by ring
  rw [Prcl_mixed_diff] at hsep
  norm_num at hsep

theorem separable_implies_zero_mixed_diff (P : ℝ → ℝ → ℝ) (hSep : IsSeparable P) :
    ∀ u₀ v₀ u₁ v₁, P u₁ v₁ - P u₁ v₀ - P u₀ v₁ + P u₀ v₀ = 0 := by
  obtain ⟨α, β, h⟩ := hSep
  intro u₀ v₀ u₁ v₁
  simp only [h]
  ring

theorem separable_implies_not_entangling (P : ℝ → ℝ → ℝ) (hSep : IsSeparable P) :
    ¬ IsEntangling P := by
  intro ⟨u₀, v₀, u₁, v₁, h⟩
  exact h (separable_implies_zero_mixed_diff P hSep u₀ v₀ u₁ v₁)

theorem separable_with_boundary_is_additive (P : ℝ → ℝ → ℝ)
    (hSep : IsSeparable P)
    (hBdryU : ∀ u, P u 0 = 2 * u)
    (hBdryV : ∀ v, P 0 v = 2 * v) :
    ∀ u v, P u v = 2 * u + 2 * v := by
  obtain ⟨α, β, hαβ⟩ := hSep

  have hα : ∀ u, α u = 2 * u - β 0 := by
    intro u
    have := hBdryU u
    rw [hαβ] at this
    linarith

  have hβ : ∀ v, β v = 2 * v - α 0 := by
    intro v
    have := hBdryV v
    rw [hαβ] at this
    linarith

  have hα0 : α 0 = -β 0 := by
    have := hα 0
    simp at this
    exact this
  intro u v
  rw [hαβ]

  have hαu := hα u
  have hβv := hβ v
  rw [hαu, hβv, hα0]
  ring

theorem no_interaction_implies_additive (F : ℝ → ℝ) (P : ℝ → ℝ → ℝ)
    (hCons : ∀ x y : ℝ, 0 < x → 0 < y → F (x * y) + F (x / y) = P (F x) (F y))
    (hNorm : F 1 = 0)
    (hNoInt : ¬ NecessityGates.HasInteraction F) :
    ∀ u v : ℝ, (∃ x y, 0 < x ∧ 0 < y ∧ F x = u ∧ F y = v) →
      P u v = 2 * u + 2 * v := by
  intro u v ⟨x, y, hx, hy, hFx, hFy⟩

  simp only [NecessityGates.HasInteraction, not_exists, not_and, not_not] at hNoInt
  have hAdd := hNoInt x y hx hy
  rw [hCons x y hx hy] at hAdd

  rw [← hFx, ← hFy]
  exact hAdd

theorem interaction_implies_entangling (F : ℝ → ℝ) (P : ℝ → ℝ → ℝ)
    (hCons : ∀ x y : ℝ, 0 < x → 0 < y → F (x * y) + F (x / y) = P (F x) (F y))
    (hNorm : F 1 = 0)
    (hSymm : ∀ x : ℝ, 0 < x → F x = F x⁻¹)
    (hInt : NecessityGates.HasInteraction F) :
    IsEntangling P := by

  by_contra hNotEnt
  simp only [IsEntangling, not_exists, not_not] at hNotEnt

  obtain ⟨x, y, hx, hy, hNeq⟩ := hInt
  have hcons := hCons x y hx hy

  have hMixed : ∀ u₀ v₀ u₁ v₁, P u₁ v₁ - P u₁ v₀ - P u₀ v₁ + P u₀ v₀ = 0 :=
    fun u₀ v₀ u₁ v₁ => hNotEnt u₀ v₀ u₁ v₁
  have hDecomp : ∀ u v, P u v = P u 0 + P 0 v - P 0 0 := by
    intro u v
    have := hMixed 0 0 u v
    linarith

  have hBdryU : ∀ u, (∃ x', 0 < x' ∧ F x' = u) → P u 0 = 2 * u := by
    intro u ⟨x', hxpos, hFx'⟩
    have hc := hCons x' 1 hxpos one_pos
    simp only [mul_one, div_one, hNorm] at hc
    rw [← hFx']
    linarith

  have hBdryV : ∀ v, (∃ y', 0 < y' ∧ F y' = v) → P 0 v = 2 * v := by
    intro v ⟨y', hypos, hFy'⟩
    have hc := hCons 1 y' one_pos hypos
    simp only [one_mul, one_div, hNorm] at hc

    have hsym := hSymm y' hypos

    rw [← hsym] at hc

    rw [← hFy']
    linarith

  have hP00 : P 0 0 = 0 := by
    have := hCons 1 1 one_pos one_pos
    simp only [mul_one, div_one, hNorm] at this
    linarith

  have hPadd : P (F x) (F y) = 2 * F x + 2 * F y := by
    rw [hDecomp]
    rw [hBdryU (F x) ⟨x, hx, rfl⟩]
    rw [hBdryV (F y) ⟨y, hy, rfl⟩]
    rw [hP00]
    ring

  rw [hcons] at hNeq
  exact hNeq hPadd

theorem entanglement_gate_theorem :
    NecessityGates.HasInteraction Cost.Jcost ∧
    IsEntangling Prcl ∧
    ¬ IsEntangling Padd := by
  refine ⟨NecessityGates.Jcost_hasInteraction, Prcl_entangling, Padd_not_entangling⟩

end EntanglementGate
end DAlembert
end Foundation
end RecognitionPhysics.Derivation
