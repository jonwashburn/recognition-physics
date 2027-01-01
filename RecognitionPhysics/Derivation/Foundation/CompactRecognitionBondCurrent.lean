import Mathlib
import RecognitionPhysics.Derivation.Cost.CompactPhaseCost

namespace RecognitionPhysics.Derivation
namespace Foundation
namespace CompactRecognitionBondCurrent

open Cost.CompactPhaseCost
open scoped BigOperators

noncomputable section

structure DirectedBond (V : Type*) where
  source : V
  target : V
  deriving DecidableEq

namespace DirectedBond

variable {V : Type*}

def reverse (e : DirectedBond V) : DirectedBond V :=
  ⟨e.target, e.source⟩

@[simp] theorem reverse_source (e : DirectedBond V) :
    e.reverse.source = e.target := rfl

@[simp] theorem reverse_target (e : DirectedBond V) :
    e.reverse.target = e.source := rfl

@[simp] theorem reverse_reverse (e : DirectedBond V) :
    e.reverse.reverse = e := by
  cases e; rfl

end DirectedBond

def hopPhase {V : Type*} (θ : V → ℝ) (e : DirectedBond V) : ℝ :=
  θ e.source - θ e.target

noncomputable def bondLoss {V : Type*} (θ : V → ℝ) (e : DirectedBond V) : ℝ :=
  compactPhaseCost (hopPhase θ e)

theorem bondLoss_nonneg {V : Type*} (θ : V → ℝ) (e : DirectedBond V) :
    0 ≤ bondLoss θ e :=
  compactPhaseCost_nonneg _

theorem bondLoss_reverse {V : Type*} (θ : V → ℝ) (e : DirectedBond V) :
    bondLoss θ e.reverse = bondLoss θ e := by
  unfold bondLoss hopPhase DirectedBond.reverse
  have h : θ e.target - θ e.source = -(θ e.source - θ e.target) := by ring
  rw [h, compactPhaseCost_even]

noncomputable def bondCurrent {V : Type*} (θ : V → ℝ) (e : DirectedBond V) : ℝ :=
  Real.sin (hopPhase θ e)

theorem bondCurrent_eq_sin {V : Type*} (θ : V → ℝ) (e : DirectedBond V) :
    bondCurrent θ e = Real.sin (θ e.source - θ e.target) :=
  rfl

theorem bondCurrent_reverse {V : Type*} (θ : V → ℝ) (e : DirectedBond V) :
    bondCurrent θ e.reverse = -bondCurrent θ e := by
  unfold bondCurrent hopPhase DirectedBond.reverse
  have h : θ e.target - θ e.source = -(θ e.source - θ e.target) := by ring
  rw [h, Real.sin_neg]

theorem phaseLine_hasDerivAt (φ : ℝ) (a : ℝ) :
    HasDerivAt (fun t : ℝ => compactPhaseCost (φ + a * t))
      (a * Real.sin φ) 0 := by
  have hlin : HasDerivAt (fun t : ℝ => a * t) a 0 := by
    have h := (hasDerivAt_id (0 : ℝ)).const_mul a
    convert h using 1
    ring
  have hid : HasDerivAt (fun t : ℝ => φ + a * t) a 0 :=
    HasDerivAt.const_add φ hlin
  have hcos :
      HasDerivAt (fun t : ℝ => Real.cos (φ + a * t))
        (-a * Real.sin φ) 0 := by
    simpa [Function.comp_def, mul_zero, add_zero, mul_comm] using
      (HasDerivAt.comp (x := (0 : ℝ))
        (Real.hasDerivAt_cos (φ + a * (0 : ℝ))) hid)
  have hsub :=
    (hasDerivAt_const (x := (0 : ℝ)) (c := (1 : ℝ))).sub hcos

  convert hsub using 1
  ring

theorem bondCurrent_is_variational {V : Type*} (θ : V → ℝ)
    (e : DirectedBond V) :
    HasDerivAt (fun t : ℝ => compactPhaseCost (hopPhase θ e + t))
      (bondCurrent θ e) 0 := by
  have h := phaseLine_hasDerivAt (hopPhase θ e) 1
  simpa [bondCurrent] using h

noncomputable def bondAction {V : Type*} (κ : ℝ) (θ : V → ℝ)
    (E : Finset (DirectedBond V)) : ℝ :=
  ∑ e ∈ E, κ * bondLoss θ e

def incidence {V : Type*} [DecidableEq V] (x : V) (e : DirectedBond V) : ℝ :=
  (if e.source = x then (1 : ℝ) else 0) -
    (if e.target = x then (1 : ℝ) else 0)

def varyAt {V : Type*} [DecidableEq V] (θ : V → ℝ) (x : V) (t : ℝ) : V → ℝ :=
  fun y => θ y + if y = x then t else 0

theorem hopPhase_varyAt {V : Type*} [DecidableEq V] (θ : V → ℝ)
    (x : V) (e : DirectedBond V) (t : ℝ) :
    hopPhase (varyAt θ x t) e =
      hopPhase θ e + incidence x e * t := by
  unfold hopPhase varyAt incidence
  by_cases hs : e.source = x <;> by_cases ht : e.target = x <;>
    simp [hs, ht] <;> ring

noncomputable def currentBoundary {V : Type*} [DecidableEq V]
    (E : Finset (DirectedBond V)) (j : DirectedBond V → ℝ) (x : V) : ℝ :=
  ∑ e ∈ E, incidence x e * j e

theorem bondAction_phase_variation_hasDerivAt {V : Type*} [DecidableEq V]
    (κ : ℝ) (θ : V → ℝ) (E : Finset (DirectedBond V)) (x : V) :
    HasDerivAt (fun t : ℝ => bondAction κ (varyAt θ x t) E)
      (κ * currentBoundary E (bondCurrent θ) x) 0 := by
  have hterm : ∀ e ∈ E,
      HasDerivAt (fun t : ℝ => κ * bondLoss (varyAt θ x t) e)
        (κ * (incidence x e * bondCurrent θ e)) 0 := by
    intro e _he
    have hphase := phaseLine_hasDerivAt (hopPhase θ e) (incidence x e)
    have hscaled := hphase.const_mul κ
    convert hscaled using 1
    funext t
    simp [bondLoss, hopPhase_varyAt]
  have hsum := HasDerivAt.sum hterm
  have hfun :
      (fun t : ℝ => bondAction κ (varyAt θ x t) E) =
        (∑ e ∈ E, fun t : ℝ => κ * bondLoss (varyAt θ x t) e) := by
    funext t
    simp [bondAction, Finset.sum_apply]
  have hderiv :
      κ * currentBoundary E (bondCurrent θ) x =
        ∑ e ∈ E, κ * (incidence x e * bondCurrent θ e) := by
    simp [currentBoundary, Finset.mul_sum]
  exact hderiv ▸ hfun ▸ hsum

def BondStationary {V : Type*} [DecidableEq V] (κ : ℝ) (θ : V → ℝ)
    (E : Finset (DirectedBond V)) : Prop :=
  ∀ x : V, deriv (fun t : ℝ => bondAction κ (varyAt θ x t) E) 0 = 0

theorem bondCurrent_continuity_of_stationary {V : Type*} [DecidableEq V]
    {κ : ℝ} (hκ : κ ≠ 0) (θ : V → ℝ) (E : Finset (DirectedBond V))
    (hst : BondStationary κ θ E) :
    ∀ x : V, currentBoundary E (bondCurrent θ) x = 0 := by
  intro x
  have hvar := (bondAction_phase_variation_hasDerivAt κ θ E x).deriv
  have hzero := hst x
  rw [hzero] at hvar
  exact (mul_eq_zero.mp hvar.symm).resolve_left hκ

theorem bondCurrent_constant_zero {V : Type*} (c : ℝ) (e : DirectedBond V) :
    bondCurrent (fun _ => c) e = 0 := by
  simp [bondCurrent, hopPhase]

theorem sin_unit_germ : HasDerivAt Real.sin 1 0 := by
  simpa [Real.cos_zero] using Real.hasDerivAt_sin (0 : ℝ)

theorem scaled_current_germ_ne_unit {κ : ℝ} (hκ : κ ≠ 1) :
    ¬ HasDerivAt (fun t : ℝ => κ * Real.sin t) 1 0 := by
  intro h
  have hκsin : HasDerivAt (fun t : ℝ => κ * Real.sin t) κ 0 := by
    simpa [Real.cos_zero, mul_one] using
      (Real.hasDerivAt_sin (0 : ℝ)).const_mul κ
  exact hκ (HasDerivAt.unique h hκsin).symm

structure CompactRecognitionBondCurrentCert : Prop where
  current_is_variational :
    ∀ {V : Type*} (θ : V → ℝ) (e : DirectedBond V),
      HasDerivAt (fun t : ℝ => compactPhaseCost (hopPhase θ e + t))
        (bondCurrent θ e) 0
  reverse_odd :
    ∀ {V : Type*} (θ : V → ℝ) (e : DirectedBond V),
      bondCurrent θ e.reverse = -bondCurrent θ e
  continuity_from_stationarity :
    ∀ {V : Type*} [DecidableEq V] {κ : ℝ}, κ ≠ 0 →
      ∀ (θ : V → ℝ) (E : Finset (DirectedBond V)),
        BondStationary κ θ E →
          ∀ x, currentBoundary E (bondCurrent θ) x = 0
  constant_phase_zero :
    ∀ {V : Type*} (c : ℝ) (e : DirectedBond V),
      bondCurrent (fun _ => c) e = 0
  scaled_germ_fails :
    ∀ {κ : ℝ}, κ ≠ 1 → ¬ HasDerivAt (fun t : ℝ => κ * Real.sin t) 1 0

theorem compactRecognitionBondCurrentCert :
    CompactRecognitionBondCurrentCert where
  current_is_variational := fun θ e => bondCurrent_is_variational θ e
  reverse_odd := fun θ e => bondCurrent_reverse θ e
  continuity_from_stationarity := fun hκ θ E hs =>
    bondCurrent_continuity_of_stationary hκ θ E hs
  constant_phase_zero := fun c e => bondCurrent_constant_zero c e
  scaled_germ_fails := fun hκ => scaled_current_germ_ne_unit hκ

end

end CompactRecognitionBondCurrent
end Foundation
end RecognitionPhysics.Derivation
