import Mathlib
import RecognitionPhysics.Derivation.Foundation.ClosedObservableFramework
import RecognitionPhysics.Derivation.Foundation.HierarchyEmergence

namespace RecognitionPhysics.Derivation
namespace Foundation
namespace HierarchyRealization

open ClosedFramework
open LedgerCanonicality
open HierarchyEmergence

structure RealizedHierarchy (F : ClosedObservableFramework) where
  baseState : F.S
  levels : ℕ → ℝ := fun k => F.r (F.T^[k] baseState)
  levels_eq : ∀ k, levels k = F.r (F.T^[k] baseState)
  levels_pos : ∀ k, 0 < levels k
  growth : 1 < levels 1 / levels 0
  ratio_self_similar :
    ∀ k, levels (k + 2) / levels (k + 1) = levels (k + 1) / levels k
  additive_posting : levels 2 = levels 1 + levels 0

theorem realized_ratio_eq_base (F : ClosedObservableFramework)
    (H : RealizedHierarchy F) :
    ∀ k, H.levels (k + 1) / H.levels k = H.levels 1 / H.levels 0 := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    have h := H.ratio_self_similar k
    rw [h, ih]

theorem realized_uniform_ratios (F : ClosedObservableFramework)
    (H : RealizedHierarchy F) :
    ∀ j k, H.levels (j + 1) / H.levels j = H.levels (k + 1) / H.levels k := by
  intro j k
  rw [realized_ratio_eq_base F H j, realized_ratio_eq_base F H k]

noncomputable def realized_to_ladder (F : ClosedObservableFramework)
    (H : RealizedHierarchy F) : UniformScaleLadder :=
  no_free_scale_forces_uniform
    H.levels
    H.levels_pos
    (realized_uniform_ratios F H)
    H.growth

theorem realized_additive_closure (F : ClosedObservableFramework)
    (H : RealizedHierarchy F) :
    (realized_to_ladder F H).levels 2 =
      (realized_to_ladder F H).levels 1 + (realized_to_ladder F H).levels 0 :=
  H.additive_posting

theorem realized_hierarchy_forces_phi (F : ClosedObservableFramework)
    (H : RealizedHierarchy F) :
    (realized_to_ladder F H).ratio = PhiForcing.φ :=
  hierarchy_emergence_forces_phi
    (realized_to_ladder F H)
    (realized_additive_closure F H)

theorem nonuniform_ratios_yield_moduli
    (F : ClosedObservableFramework)
    (levels : ℕ → ℝ)
    (levels_pos : ∀ k, 0 < levels k)
    (_levels_from_carrier : ∀ k, ∃ s : F.S, F.r s = levels k)
    (carrier_lifts_perturbations :
      ∀ (_k : ℕ) (v : ℝ), 0 < v →
        ∃ s : F.S, F.r s = v) :
    (∃ j k, levels (j + 1) / levels j ≠ levels (k + 1) / levels k) →
    ∃ (embed : ℝ → F.S), Function.Injective embed := by
  intro ⟨j, _, _⟩
  have h_pos : 0 < levels (j + 1) := levels_pos (j + 1)
  have h_ne : levels (j + 1) ≠ 0 := ne_of_gt h_pos
  choose lift h_lift using fun (t : ℝ) =>
    carrier_lifts_perturbations (j + 1) (levels (j + 1) * Real.exp t)
      (mul_pos h_pos (Real.exp_pos t))
  refine ⟨lift, fun t₁ t₂ h_eq => ?_⟩
  have h1 : F.r (lift t₁) = levels (j + 1) * Real.exp t₁ := h_lift t₁
  have h2 : F.r (lift t₂) = levels (j + 1) * Real.exp t₂ := h_lift t₂
  have h3 : F.r (lift t₁) = F.r (lift t₂) := by rw [h_eq]
  rw [h1, h2] at h3
  exact Real.exp_injective (mul_left_cancel₀ h_ne h3)

theorem no_moduli_forces_uniform_ratios
    (F : ClosedObservableFramework)
    (levels : ℕ → ℝ)
    (levels_pos : ∀ k, 0 < levels k)
    (_levels_from_carrier : ∀ k, ∃ s : F.S, F.r s = levels k)
    (carrier_lifts_perturbations :
      ∀ (_k : ℕ) (v : ℝ), 0 < v → ∃ s : F.S, F.r s = v) :
    ∀ j k, levels (j + 1) / levels j = levels (k + 1) / levels k := by
  by_contra h
  push_neg at h
  have ⟨embed, h_inj⟩ := nonuniform_ratios_yield_moduli
    F levels levels_pos _levels_from_carrier carrier_lifts_perturbations h
  exact F.no_continuous_moduli embed h_inj

end HierarchyRealization
end Foundation
end RecognitionPhysics.Derivation
