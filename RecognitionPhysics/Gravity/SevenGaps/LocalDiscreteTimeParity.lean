import Mathlib

namespace RecognitionPhysics
namespace Gravity
namespace SevenGaps
namespace LocalDiscreteTimeParity

open Finset Real

abbrev Hop := Fin 3 → ℤ

noncomputable def symbol (F : Finset Hop) (w : Hop → ℝ) (k0 k1 k2 : ℝ) : ℝ :=
  ∑ h ∈ F, w h * Real.cos ((h 0 : ℝ) * k0 + (h 1 : ℝ) * k1 + (h 2 : ℝ) * k2)

def W (F : Finset Hop) (w : Hop → ℝ) (i j : Fin 3) : ℝ :=
  ∑ h ∈ F, if Odd (h i) ∧ Odd (h j) then w h else 0

def Wc (F : Finset Hop) (w : Hop → ℝ) : ℝ :=
  ∑ h ∈ F, if Odd (h 0) ∧ Odd (h 1) ∧ Odd (h 2) then w h else 0

def sg (n : ℤ) : ℝ := if Odd n then -1 else 1

theorem sg_add (a b : ℤ) : sg (a + b) = sg a * sg b := by
  unfold sg
  rcases Int.even_or_odd a with ha | ha <;> rcases Int.even_or_odd b with hb | hb
  · have : ¬Odd (a + b) := Int.not_odd_iff_even.mpr (ha.add hb)
    simp [this, Int.not_odd_iff_even.mpr ha, Int.not_odd_iff_even.mpr hb]
  · have : Odd (a + b) := ha.add_odd hb
    simp [this, Int.not_odd_iff_even.mpr ha, hb]
  · have : Odd (a + b) := ha.add_even hb
    simp [this, ha, Int.not_odd_iff_even.mpr hb]
  · have : ¬Odd (a + b) := Int.not_odd_iff_even.mpr (ha.add_odd hb)
    simp [this, ha, hb]

theorem cos_int_mul_pi (n : ℤ) : Real.cos ((n : ℝ) * π) = sg n := by
  unfold sg
  rcases Int.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have ho : ¬ Odd (2 * m) := Int.not_odd_iff_even.mpr (even_two_mul m)
    rw [if_neg ho]
    have h : ((2 * m : ℤ) : ℝ) * π = (m : ℝ) * (2 * π) := by push_cast; ring
    rw [h, Real.cos_int_mul_two_pi]
  · have ho : Odd (2 * m + 1) := odd_two_mul_add_one m
    rw [if_pos ho]
    have h : ((2 * m + 1 : ℤ) : ℝ) * π = (m : ℝ) * (2 * π) + π := by push_cast; ring
    rw [h, Real.cos_int_mul_two_pi_add_pi]

variable (F : Finset Hop) (w : Hop → ℝ)

theorem symbol_O : symbol F w 0 0 0 = ∑ h ∈ F, w h := by
  unfold symbol
  refine Finset.sum_congr rfl fun h _ => ?_
  simp

theorem symbol_X0 : symbol F w π 0 0 = ∑ h ∈ F, w h * sg (h 0) := by
  unfold symbol
  refine Finset.sum_congr rfl fun h _ => ?_
  have e : (h 0 : ℝ) * π + (h 1 : ℝ) * 0 + (h 2 : ℝ) * 0 = ((h 0 : ℤ) : ℝ) * π := by ring
  rw [e, cos_int_mul_pi]

theorem symbol_X1 : symbol F w 0 π 0 = ∑ h ∈ F, w h * sg (h 1) := by
  unfold symbol
  refine Finset.sum_congr rfl fun h _ => ?_
  have e : (h 0 : ℝ) * 0 + (h 1 : ℝ) * π + (h 2 : ℝ) * 0 = ((h 1 : ℤ) : ℝ) * π := by ring
  rw [e, cos_int_mul_pi]

theorem symbol_X2 : symbol F w 0 0 π = ∑ h ∈ F, w h * sg (h 2) := by
  unfold symbol
  refine Finset.sum_congr rfl fun h _ => ?_
  have e : (h 0 : ℝ) * 0 + (h 1 : ℝ) * 0 + (h 2 : ℝ) * π = ((h 2 : ℤ) : ℝ) * π := by ring
  rw [e, cos_int_mul_pi]

theorem symbol_M01 : symbol F w π π 0 = ∑ h ∈ F, w h * (sg (h 0) * sg (h 1)) := by
  unfold symbol
  refine Finset.sum_congr rfl fun h _ => ?_
  have e : (h 0 : ℝ) * π + (h 1 : ℝ) * π + (h 2 : ℝ) * 0 = ((h 0 + h 1 : ℤ) : ℝ) * π := by
    push_cast; ring
  rw [e, cos_int_mul_pi, sg_add]

theorem symbol_M02 : symbol F w π 0 π = ∑ h ∈ F, w h * (sg (h 0) * sg (h 2)) := by
  unfold symbol
  refine Finset.sum_congr rfl fun h _ => ?_
  have e : (h 0 : ℝ) * π + (h 1 : ℝ) * 0 + (h 2 : ℝ) * π = ((h 0 + h 2 : ℤ) : ℝ) * π := by
    push_cast; ring
  rw [e, cos_int_mul_pi, sg_add]

theorem symbol_M12 : symbol F w 0 π π = ∑ h ∈ F, w h * (sg (h 1) * sg (h 2)) := by
  unfold symbol
  refine Finset.sum_congr rfl fun h _ => ?_
  have e : (h 0 : ℝ) * 0 + (h 1 : ℝ) * π + (h 2 : ℝ) * π = ((h 1 + h 2 : ℤ) : ℝ) * π := by
    push_cast; ring
  rw [e, cos_int_mul_pi, sg_add]

theorem symbol_R : symbol F w π π π = ∑ h ∈ F, w h * (sg (h 0) * sg (h 1) * sg (h 2)) := by
  unfold symbol
  refine Finset.sum_congr rfl fun h _ => ?_
  have e : (h 0 : ℝ) * π + (h 1 : ℝ) * π + (h 2 : ℝ) * π
      = ((h 0 + h 1 + h 2 : ℤ) : ℝ) * π := by
    push_cast; ring
  rw [e, cos_int_mul_pi, sg_add, sg_add]

theorem edgeMid01_eq :
    symbol F w π π 0
      = symbol F w π 0 0 + symbol F w 0 π 0 - symbol F w 0 0 0 + 4 * W F w 0 1 := by
  rw [symbol_M01, symbol_X0, symbol_X1, symbol_O, W]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun h _ => ?_
  unfold sg
  by_cases o0 : Odd (h 0) <;> by_cases o1 : Odd (h 1) <;>
    simp only [o0, o1, and_true, and_false, ↓reduceIte] <;> ring

theorem edgeMid02_eq :
    symbol F w π 0 π
      = symbol F w π 0 0 + symbol F w 0 0 π - symbol F w 0 0 0 + 4 * W F w 0 2 := by
  rw [symbol_M02, symbol_X0, symbol_X2, symbol_O, W]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun h _ => ?_
  unfold sg
  by_cases o0 : Odd (h 0) <;> by_cases o2 : Odd (h 2) <;>
    simp only [o0, o2, and_true, and_false, ↓reduceIte] <;> ring

theorem edgeMid12_eq :
    symbol F w 0 π π
      = symbol F w 0 π 0 + symbol F w 0 0 π - symbol F w 0 0 0 + 4 * W F w 1 2 := by
  rw [symbol_M12, symbol_X1, symbol_X2, symbol_O, W]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun h _ => ?_
  unfold sg
  by_cases o1 : Odd (h 1) <;> by_cases o2 : Odd (h 2) <;>
    simp only [o1, o2, and_true, and_false, ↓reduceIte] <;> ring

theorem zoneCorner_eq :
    symbol F w π π π
      = symbol F w π π 0 + symbol F w π 0 π + symbol F w 0 π π
        - symbol F w π 0 0 - symbol F w 0 π 0 - symbol F w 0 0 π
        + symbol F w 0 0 0 - 8 * Wc F w := by
  rw [symbol_R, symbol_M01, symbol_M02, symbol_M12, symbol_X0, symbol_X1, symbol_X2,
    symbol_O, Wc]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun h _ => ?_
  unfold sg
  by_cases o0 : Odd (h 0) <;> by_cases o1 : Odd (h 1) <;> by_cases o2 : Odd (h 2) <;>
    simp only [o0, o1, o2, and_true, and_false, ↓reduceIte] <;> ring

def Stable : Prop :=
  ∀ k0 k1 k2 : ℝ, -1 ≤ symbol F w k0 k1 k2 ∧ symbol F w k0 k1 k2 ≤ 1

structure AxisEnds : Prop where
  zero : symbol F w 0 0 0 = 1
  x0 : symbol F w π 0 0 = -1
  x1 : symbol F w 0 π 0 = -1
  x2 : symbol F w 0 0 π = -1

theorem axisEnds_of_exact (h0 : ∀ κ, symbol F w κ 0 0 = Real.cos κ)
    (h1 : ∀ κ, symbol F w 0 κ 0 = Real.cos κ) (h2 : ∀ κ, symbol F w 0 0 κ = Real.cos κ) :
    AxisEnds F w :=
  ⟨by rw [h0 0, Real.cos_zero], by rw [h0 π, Real.cos_pi], by rw [h1 π, Real.cos_pi],
    by rw [h2 π, Real.cos_pi]⟩

variable {F w}

theorem diagonal_weight (hs : Stable F w) (ha : AxisEnds F w) :
    (1 / 2 ≤ W F w 0 1 ∧ W F w 0 1 ≤ 1) ∧ (1 / 2 ≤ W F w 0 2 ∧ W F w 0 2 ≤ 1) ∧
    (1 / 2 ≤ W F w 1 2 ∧ W F w 1 2 ≤ 1) ∧ 0 ≤ Wc F w ∧
    1 - symbol F w π π π ≤ 8 * Wc F w := by
  have m01 := edgeMid01_eq F w
  have m02 := edgeMid02_eq F w
  have m12 := edgeMid12_eq F w
  have r := zoneCorner_eq F w
  simp only [ha.zero, ha.x0, ha.x1, ha.x2] at m01 m02 m12 r
  obtain ⟨a01, b01⟩ := hs π π 0
  obtain ⟨a02, b02⟩ := hs π 0 π
  obtain ⟨a12, b12⟩ := hs 0 π π
  obtain ⟨aR, bR⟩ := hs π π π
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    by linarith, by linarith⟩

theorem zoneCorner_freq_bound (hs : Stable F w) (ha : AxisEnds F w) (ω : ℝ)
    (hω : Real.cos ω = symbol F w π π π) : Real.sin (ω / 2) ^ 2 ≤ 4 * Wc F w := by
  have h2 : Real.cos ω = 2 * Real.cos (ω / 2) ^ 2 - 1 := by
    rw [← Real.cos_two_mul]; congr 1; ring
  have h3 := Real.sin_sq_add_cos_sq (ω / 2)
  have hb := (diagonal_weight hs ha).2.2.2.2
  linarith

theorem corner_weight_pos (hs : Stable F w) (ha : AxisEnds F w)
    (hR : symbol F w π π π ≠ 1) : 0 < Wc F w := by
  obtain ⟨_, _, _, h0, hb⟩ := diagonal_weight hs ha
  rcases h0.lt_or_eq with h | h
  · exact h
  · exfalso
    have := (hs π π π).2
    apply hR
    rw [← h] at hb
    linarith

theorem corner_weight_zero (hs : Stable F w) (ha : AxisEnds F w) (h0 : Wc F w = 0) :
    symbol F w π π π = 1 ∧ symbol F w π π 0 = -1 ∧ symbol F w π 0 π = -1 ∧
    symbol F w 0 π π = -1 := by
  have m01 := edgeMid01_eq F w
  have m02 := edgeMid02_eq F w
  have m12 := edgeMid12_eq F w
  have r := zoneCorner_eq F w
  simp only [ha.zero, ha.x0, ha.x1, ha.x2] at m01 m02 m12 r
  rw [h0] at r
  obtain ⟨a01, _⟩ := hs π π 0
  obtain ⟨a02, _⟩ := hs π 0 π
  obtain ⟨a12, _⟩ := hs 0 π π
  obtain ⟨_, bR⟩ := hs π π π
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem corner_weight_of_ceiling (hs : Stable F w) (ha : AxisEnds F w)
    (hR : symbol F w π π π = -1) : 1 / 4 ≤ Wc F w := by
  have hb := (diagonal_weight hs ha).2.2.2.2
  rw [hR] at hb
  linarith

variable (F) in

theorem diagonal_weight_scaled (w' : Hop → ℝ) (c : ℝ)
    (hs : ∀ k0 k1 k2 : ℝ, -c ≤ symbol F w' k0 k1 k2 ∧ symbol F w' k0 k1 k2 ≤ c)
    (h0 : symbol F w' 0 0 0 = c) (hx0 : symbol F w' π 0 0 = -c)
    (hx1 : symbol F w' 0 π 0 = -c) (hx2 : symbol F w' 0 0 π = -c) :
    (c / 2 ≤ W F w' 0 1 ∧ W F w' 0 1 ≤ c) ∧ (c / 2 ≤ W F w' 0 2 ∧ W F w' 0 2 ≤ c) ∧
    (c / 2 ≤ W F w' 1 2 ∧ W F w' 1 2 ≤ c) ∧ 0 ≤ Wc F w' ∧
    c - symbol F w' π π π ≤ 8 * Wc F w' := by
  have m01 := edgeMid01_eq F w'
  have m02 := edgeMid02_eq F w'
  have m12 := edgeMid12_eq F w'
  have r := zoneCorner_eq F w'
  simp only [h0, hx0, hx1, hx2] at m01 m02 m12 r
  obtain ⟨a01, b01⟩ := hs π π 0
  obtain ⟨a02, b02⟩ := hs π 0 π
  obtain ⟨a12, b12⟩ := hs 0 π π
  obtain ⟨aR, bR⟩ := hs π π π
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    by linarith, by linarith⟩

section Forms

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

noncomputable def vsymbol (F : Finset Hop) (w : Hop → V) (k0 k1 k2 : ℝ) : V :=
  ∑ h ∈ F, Real.cos ((h 0 : ℝ) * k0 + (h 1 : ℝ) * k1 + (h 2 : ℝ) * k2) • w h

def vW (F : Finset Hop) (w : Hop → V) (i j : Fin 3) : V :=
  ∑ h ∈ F, if Odd (h i) ∧ Odd (h j) then w h else 0

def vWc (F : Finset Hop) (w : Hop → V) : V :=
  ∑ h ∈ F, if Odd (h 0) ∧ Odd (h 1) ∧ Odd (h 2) then w h else 0

theorem map_vsymbol (F : Finset Hop) (w : Hop → V) (φ : V →ₗ[ℝ] ℝ) (k0 k1 k2 : ℝ) :
    φ (vsymbol F w k0 k1 k2) = symbol F (fun h => φ (w h)) k0 k1 k2 := by
  simp only [vsymbol, symbol, map_sum, map_smul, smul_eq_mul, mul_comm]

theorem map_vW (F : Finset Hop) (w : Hop → V) (φ : V →ₗ[ℝ] ℝ) (i j : Fin 3) :
    φ (vW F w i j) = W F (fun h => φ (w h)) i j := by
  simp only [vW, W, map_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  split_ifs <;> simp

theorem map_vWc (F : Finset Hop) (w : Hop → V) (φ : V →ₗ[ℝ] ℝ) :
    φ (vWc F w) = Wc F (fun h => φ (w h)) := by
  simp only [vWc, Wc, map_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  split_ifs <;> simp

end Forms

section Internal

open scoped Matrix

def qform {n : ℕ} (v : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ℝ where
  toFun X := v ⬝ᵥ (X *ᵥ v)
  map_add' X Y := by simp [Matrix.add_mulVec, dotProduct_add]
  map_smul' r X := by simp [Matrix.smul_mulVec, dotProduct_smul]

theorem matrix_diagonal_weight {n : ℕ} (w : Hop → Matrix (Fin n) (Fin n) ℝ)
    (hs : ∀ (k0 k1 k2 : ℝ) (v : Fin n → ℝ), -(v ⬝ᵥ v) ≤ v ⬝ᵥ (vsymbol F w k0 k1 k2 *ᵥ v) ∧
      v ⬝ᵥ (vsymbol F w k0 k1 k2 *ᵥ v) ≤ v ⬝ᵥ v)
    (h0 : vsymbol F w 0 0 0 = 1) (hx0 : vsymbol F w π 0 0 = -1)
    (hx1 : vsymbol F w 0 π 0 = -1) (hx2 : vsymbol F w 0 0 π = -1) (v : Fin n → ℝ) :
    ((v ⬝ᵥ v) / 2 ≤ v ⬝ᵥ (vW F w 0 1 *ᵥ v) ∧ v ⬝ᵥ (vW F w 0 1 *ᵥ v) ≤ v ⬝ᵥ v) ∧
    ((v ⬝ᵥ v) / 2 ≤ v ⬝ᵥ (vW F w 0 2 *ᵥ v) ∧ v ⬝ᵥ (vW F w 0 2 *ᵥ v) ≤ v ⬝ᵥ v) ∧
    ((v ⬝ᵥ v) / 2 ≤ v ⬝ᵥ (vW F w 1 2 *ᵥ v) ∧ v ⬝ᵥ (vW F w 1 2 *ᵥ v) ≤ v ⬝ᵥ v) ∧
    0 ≤ v ⬝ᵥ (vWc F w *ᵥ v) ∧
    v ⬝ᵥ v - v ⬝ᵥ (vsymbol F w π π π *ᵥ v) ≤ 8 * v ⬝ᵥ (vWc F w *ᵥ v) := by
  have e : ∀ X : Matrix (Fin n) (Fin n) ℝ, v ⬝ᵥ (X *ᵥ v) = qform v X := fun _ => rfl
  have c0 : qform v (1 : Matrix (Fin n) (Fin n) ℝ) = v ⬝ᵥ v := by simp [qform]
  have c1 : qform v (-1 : Matrix (Fin n) (Fin n) ℝ) = -(v ⬝ᵥ v) := by
    simp [qform, Matrix.neg_mulVec, dotProduct_neg]
  have hs' : ∀ k0 k1 k2 : ℝ, -(v ⬝ᵥ v) ≤ symbol F (fun h => qform v (w h)) k0 k1 k2 ∧
      symbol F (fun h => qform v (w h)) k0 k1 k2 ≤ v ⬝ᵥ v := by
    intro k0 k1 k2
    have := hs k0 k1 k2 v
    rw [e, map_vsymbol] at this
    exact this
  have g0 := congrArg (qform v) h0
  have g1 := congrArg (qform v) hx0
  have g2 := congrArg (qform v) hx1
  have g3 := congrArg (qform v) hx2
  rw [map_vsymbol] at g0 g1 g2 g3
  rw [c0] at g0
  rw [c1] at g1 g2 g3
  have key := diagonal_weight_scaled F _ _ hs' g0 g1 g2 g3
  simp only [e, map_vsymbol, map_vW, map_vWc]
  exact key

theorem matrix_corner_weight_zero {n : ℕ} (w : Hop → Matrix (Fin n) (Fin n) ℝ)
    (hs : ∀ (k0 k1 k2 : ℝ) (v : Fin n → ℝ), -(v ⬝ᵥ v) ≤ v ⬝ᵥ (vsymbol F w k0 k1 k2 *ᵥ v) ∧
      v ⬝ᵥ (vsymbol F w k0 k1 k2 *ᵥ v) ≤ v ⬝ᵥ v)
    (h0 : vsymbol F w 0 0 0 = 1) (hx0 : vsymbol F w π 0 0 = -1)
    (hx1 : vsymbol F w 0 π 0 = -1) (hx2 : vsymbol F w 0 0 π = -1) (hc : vWc F w = 0)
    (v : Fin n → ℝ) : v ⬝ᵥ (vsymbol F w π π π *ᵥ v) = v ⬝ᵥ v := by
  obtain ⟨_, _, _, _, hb⟩ := matrix_diagonal_weight w hs h0 hx0 hx1 hx2 v
  rw [hc] at hb
  have := (hs π π π v).2
  simp at hb
  linarith

end Internal

theorem axis_curvature (A B : ℝ) :
    deriv (deriv fun κ : ℝ => A + B * Real.cos κ) 0 = -B := by
  have h1 : ∀ x, HasDerivAt (fun κ : ℝ => A + B * Real.cos κ) (-(B * Real.sin x)) x := by
    intro x
    have := ((Real.hasDerivAt_cos x).const_mul B).const_add A
    simpa [mul_neg] using this
  have hd : deriv (fun κ : ℝ => A + B * Real.cos κ) = fun x => -(B * Real.sin x) :=
    funext fun x => (h1 x).deriv
  rw [hd]
  have h2 : HasDerivAt (fun x : ℝ => -(B * Real.sin x)) (-(B * Real.cos 0)) 0 :=
    ((Real.hasDerivAt_sin 0).const_mul B).neg
  rw [h2.deriv, Real.cos_zero, mul_one]

theorem cos_hop_of_abs_le_one (n : ℤ) (hn : |n| ≤ 1) (κ : ℝ) :
    Real.cos ((n : ℝ) * κ) = if n = 0 then 1 else Real.cos κ := by
  have h := abs_le.mp hn
  obtain ⟨hl, hu⟩ := h
  interval_cases n <;> simp

variable (F w)

theorem rangeOne_axis0 (hF : ∀ h ∈ F, ∀ j, |h j| ≤ 1) (κ : ℝ) :
    symbol F w κ 0 0 = (∑ h ∈ F, if h 0 = 0 then w h else 0)
      + (∑ h ∈ F, if h 0 = 0 then 0 else w h) * Real.cos κ := by
  unfold symbol
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun h hh => ?_
  have e : (h 0 : ℝ) * κ + (h 1 : ℝ) * 0 + (h 2 : ℝ) * 0 = (h 0 : ℝ) * κ := by ring
  rw [e, cos_hop_of_abs_le_one (h 0) (hF h hh 0)]
  by_cases h0 : h 0 = 0 <;> simp [h0]

theorem rangeOne_axis1 (hF : ∀ h ∈ F, ∀ j, |h j| ≤ 1) (κ : ℝ) :
    symbol F w 0 κ 0 = (∑ h ∈ F, if h 1 = 0 then w h else 0)
      + (∑ h ∈ F, if h 1 = 0 then 0 else w h) * Real.cos κ := by
  unfold symbol
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun h hh => ?_
  have e : (h 0 : ℝ) * 0 + (h 1 : ℝ) * κ + (h 2 : ℝ) * 0 = (h 1 : ℝ) * κ := by ring
  rw [e, cos_hop_of_abs_le_one (h 1) (hF h hh 1)]
  by_cases h1 : h 1 = 0 <;> simp [h1]

theorem rangeOne_axis2 (hF : ∀ h ∈ F, ∀ j, |h j| ≤ 1) (κ : ℝ) :
    symbol F w 0 0 κ = (∑ h ∈ F, if h 2 = 0 then w h else 0)
      + (∑ h ∈ F, if h 2 = 0 then 0 else w h) * Real.cos κ := by
  unfold symbol
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun h hh => ?_
  have e : (h 0 : ℝ) * 0 + (h 1 : ℝ) * 0 + (h 2 : ℝ) * κ = (h 2 : ℝ) * κ := by ring
  rw [e, cos_hop_of_abs_le_one (h 2) (hF h hh 2)]
  by_cases h2 : h 2 = 0 <;> simp [h2]

theorem axis_exact_of_curvature (A B : ℝ) (h0 : A + B * Real.cos 0 = 1)
    (hc : deriv (deriv fun κ : ℝ => A + B * Real.cos κ) 0 = -1) (κ : ℝ) :
    A + B * Real.cos κ = Real.cos κ := by
  rw [axis_curvature] at hc
  rw [Real.cos_zero] at h0
  have hB : B = 1 := by linarith
  have hA : A = 0 := by linarith
  rw [hA, hB]; ring

theorem rangeOne_axis0_exact (hF : ∀ h ∈ F, ∀ j, |h j| ≤ 1) (h0 : symbol F w 0 0 0 = 1)
    (hc : deriv (deriv fun κ => symbol F w κ 0 0) 0 = -1) (κ : ℝ) :
    symbol F w κ 0 0 = Real.cos κ := by
  have hf : (fun κ => symbol F w κ 0 0) = fun κ =>
      (∑ h ∈ F, if h 0 = 0 then w h else 0)
        + (∑ h ∈ F, if h 0 = 0 then 0 else w h) * Real.cos κ :=
    funext fun κ => rangeOne_axis0 F w hF κ
  rw [hf] at hc
  have h0' := h0
  rw [rangeOne_axis0 F w hF 0] at h0'
  rw [rangeOne_axis0 F w hF κ]
  exact axis_exact_of_curvature _ _ h0' hc κ

theorem rangeOne_axis1_exact (hF : ∀ h ∈ F, ∀ j, |h j| ≤ 1) (h0 : symbol F w 0 0 0 = 1)
    (hc : deriv (deriv fun κ => symbol F w 0 κ 0) 0 = -1) (κ : ℝ) :
    symbol F w 0 κ 0 = Real.cos κ := by
  have hf : (fun κ => symbol F w 0 κ 0) = fun κ =>
      (∑ h ∈ F, if h 1 = 0 then w h else 0)
        + (∑ h ∈ F, if h 1 = 0 then 0 else w h) * Real.cos κ :=
    funext fun κ => rangeOne_axis1 F w hF κ
  rw [hf] at hc
  have h0' := h0
  rw [rangeOne_axis1 F w hF 0] at h0'
  rw [rangeOne_axis1 F w hF κ]
  exact axis_exact_of_curvature _ _ h0' hc κ

theorem rangeOne_axis2_exact (hF : ∀ h ∈ F, ∀ j, |h j| ≤ 1) (h0 : symbol F w 0 0 0 = 1)
    (hc : deriv (deriv fun κ => symbol F w 0 0 κ) 0 = -1) (κ : ℝ) :
    symbol F w 0 0 κ = Real.cos κ := by
  have hf : (fun κ => symbol F w 0 0 κ) = fun κ =>
      (∑ h ∈ F, if h 2 = 0 then w h else 0)
        + (∑ h ∈ F, if h 2 = 0 then 0 else w h) * Real.cos κ :=
    funext fun κ => rangeOne_axis2 F w hF κ
  rw [hf] at hc
  have h0' := h0
  rw [rangeOne_axis2 F w hF 0] at h0'
  rw [rangeOne_axis2 F w hF κ]
  exact axis_exact_of_curvature _ _ h0' hc κ

theorem rangeOne_axisEnds (hF : ∀ h ∈ F, ∀ j, |h j| ≤ 1) (h0 : symbol F w 0 0 0 = 1)
    (hc0 : deriv (deriv fun κ => symbol F w κ 0 0) 0 = -1)
    (hc1 : deriv (deriv fun κ => symbol F w 0 κ 0) 0 = -1)
    (hc2 : deriv (deriv fun κ => symbol F w 0 0 κ) 0 = -1) : AxisEnds F w :=
  axisEnds_of_exact F w (rangeOne_axis0_exact F w hF h0 hc0)
    (rangeOne_axis1_exact F w hF h0 hc1) (rangeOne_axis2_exact F w hF h0 hc2)

def CornerType (s : Hop) : Prop := ∀ j, Odd (s j)

theorem cornerType_equal_parity (hops : List Hop) (h : ∀ s ∈ hops, CornerType s)
    (i j : Fin 3) : Even ((hops.map (fun s => s i)).sum - (hops.map (fun s => s j)).sum) := by
  induction hops with
  | nil => simp
  | cons s rest ih =>
    have hs : CornerType s := h s List.mem_cons_self
    have hrest : ∀ t ∈ rest, CornerType t := fun t ht => h t (List.mem_cons_of_mem _ ht)
    have e1 := ih hrest
    have e2 : Even (s i - s j) := (hs i).sub_odd (hs j)
    simp only [List.map_cons, List.sum_cons]
    have := e2.add e1
    convert this using 1
    ring

noncomputable def axisTwo (k0 k1 k2 : ℝ) : ℝ :=
  -5 / 16 + (1 / 4 * Real.cos k0 + 3 / 16 * Real.cos (2 * k0))
    + (1 / 4 * Real.cos k1 + 3 / 16 * Real.cos (2 * k1))
    + (1 / 4 * Real.cos k2 + 3 / 16 * Real.cos (2 * k2))

theorem axisTwo_eq (k0 k1 k2 : ℝ) :
    axisTwo k0 k1 k2 = 1 + ((3 / 8) * (1 - Real.cos k0) ^ 2 - (1 - Real.cos k0))
      + ((3 / 8) * (1 - Real.cos k1) ^ 2 - (1 - Real.cos k1))
      + ((3 / 8) * (1 - Real.cos k2) ^ 2 - (1 - Real.cos k2)) := by
  unfold axisTwo
  rw [Real.cos_two_mul, Real.cos_two_mul, Real.cos_two_mul]
  ring

theorem axisTwo_term_bounds (x : ℝ) :
    -(2 / 3) ≤ (3 / 8) * (1 - Real.cos x) ^ 2 - (1 - Real.cos x) ∧
      (3 / 8) * (1 - Real.cos x) ^ 2 - (1 - Real.cos x) ≤ 0 := by
  have hl := Real.neg_one_le_cos x
  have hu := Real.cos_le_one x
  constructor
  · nlinarith [sq_nonneg (1 - Real.cos x - 4 / 3)]
  · nlinarith

theorem axisTwo_stable (k0 k1 k2 : ℝ) : -1 ≤ axisTwo k0 k1 k2 ∧ axisTwo k0 k1 k2 ≤ 1 := by
  rw [axisTwo_eq]
  obtain ⟨a0, b0⟩ := axisTwo_term_bounds k0
  obtain ⟨a1, b1⟩ := axisTwo_term_bounds k1
  obtain ⟨a2, b2⟩ := axisTwo_term_bounds k2
  constructor <;> linarith

theorem axisTwo_eq_one_iff (k0 k1 k2 : ℝ) :
    axisTwo k0 k1 k2 = 1 ↔ Real.cos k0 = 1 ∧ Real.cos k1 = 1 ∧ Real.cos k2 = 1 := by
  rw [axisTwo_eq]
  obtain ⟨_, b0⟩ := axisTwo_term_bounds k0
  obtain ⟨_, b1⟩ := axisTwo_term_bounds k1
  obtain ⟨_, b2⟩ := axisTwo_term_bounds k2
  have z : ∀ x : ℝ, (3 / 8) * (1 - Real.cos x) ^ 2 - (1 - Real.cos x) = 0 → Real.cos x = 1 := by
    intro x hx
    have hl := Real.neg_one_le_cos x
    have hu := Real.cos_le_one x
    have : (1 - Real.cos x) * ((3 / 8) * (1 - Real.cos x) - 1) = 0 := by linear_combination hx
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · nlinarith
  constructor
  · intro h
    exact ⟨z k0 (by linarith), z k1 (by linarith), z k2 (by linarith)⟩
  · rintro ⟨h0, h1, h2⟩
    rw [h0, h1, h2]; ring

theorem axisTwo_long_wave (k0 k1 k2 : ℝ) (h0 : |k0| ≤ 1) (h1 : |k1| ≤ 1) (h2 : |k2| ≤ 1) :
    |axisTwo k0 k1 k2 - (1 - (k0 ^ 2 + k1 ^ 2 + k2 ^ 2) / 2)|
      ≤ (7 / 48) * (k0 ^ 4 + k1 ^ 4 + k2 ^ 4) := by
  have one : ∀ x : ℝ, |x| ≤ 1 →
      -((7 / 48) * x ^ 4) ≤ ((3 / 8) * (1 - Real.cos x) ^ 2 - (1 - Real.cos x)) + x ^ 2 / 2 ∧
        ((3 / 8) * (1 - Real.cos x) ^ 2 - (1 - Real.cos x)) + x ^ 2 / 2
          ≤ (7 / 48) * x ^ 4 := by
    intro x hx
    have hb := Real.cos_bound hx
    have hx4 : |x| ^ 4 = x ^ 4 := by
      rw [pow_abs]; exact abs_of_nonneg (by positivity)
    rw [hx4, abs_le] at hb
    obtain ⟨_, hb2⟩ := hb
    have hc1 : 1 - x ^ 2 / 2 ≤ Real.cos x := Real.one_sub_sq_div_two_le_cos
    have hc2 := Real.cos_le_one x
    have hy0 : 0 ≤ 1 - Real.cos x := by linarith
    have hy1 : 1 - Real.cos x ≤ x ^ 2 / 2 := by linarith
    have hsq : (1 - Real.cos x) ^ 2 ≤ (x ^ 2 / 2) ^ 2 := pow_le_pow_left₀ hy0 hy1 2
    have hx4n : 0 ≤ x ^ 4 := by positivity
    constructor
    · nlinarith [sq_nonneg (1 - Real.cos x)]
    · nlinarith [sq_nonneg (1 - Real.cos x)]
  obtain ⟨l0, u0⟩ := one k0 h0
  obtain ⟨l1, u1⟩ := one k1 h1
  obtain ⟨l2, u2⟩ := one k2 h2
  rw [axisTwo_eq, abs_le]
  constructor <;> linarith

theorem axisTwo_axis_end : axisTwo π 0 0 = 1 / 2 := by
  norm_num [axisTwo_eq, Real.cos_pi]

theorem axisTwo_zoneCorner : axisTwo π π π = -1 / 2 := by
  norm_num [axisTwo_eq, Real.cos_pi]

def axisTwoHops : Finset Hop :=
  {![0, 0, 0], ![1, 0, 0], ![-1, 0, 0], ![0, 1, 0], ![0, -1, 0], ![0, 0, 1], ![0, 0, -1],
   ![2, 0, 0], ![-2, 0, 0], ![0, 2, 0], ![0, -2, 0], ![0, 0, 2], ![0, 0, -2]}

noncomputable def axisTwoWeight (h : Hop) : ℝ :=
  if h = ![0, 0, 0] then -5 / 16 else if |h 0| + |h 1| + |h 2| = 1 then 1 / 8 else 3 / 32

theorem axisTwo_symbol (k0 k1 k2 : ℝ) :
    symbol axisTwoHops axisTwoWeight k0 k1 k2 = axisTwo k0 k1 k2 := by
  simp (config := { decide := true }) [symbol, axisTwoHops, axisTwoWeight, axisTwo,
    Finset.sum_insert, Real.cos_neg]
  ring_nf

theorem axisTwo_Wc : Wc axisTwoHops axisTwoWeight = 0 := by
  simp (config := { decide := true }) [Wc, axisTwoHops, Finset.sum_insert]

theorem axisTwo_counterexample :
    Stable axisTwoHops axisTwoWeight ∧ Wc axisTwoHops axisTwoWeight = 0 ∧
      symbol axisTwoHops axisTwoWeight π π π = -1 / 2 ∧
      symbol axisTwoHops axisTwoWeight π 0 0 = 1 / 2 ∧
      ¬ AxisEnds axisTwoHops axisTwoWeight := by
  refine ⟨fun k0 k1 k2 => by rw [axisTwo_symbol]; exact axisTwo_stable k0 k1 k2, axisTwo_Wc,
    by rw [axisTwo_symbol]; exact axisTwo_zoneCorner,
    by rw [axisTwo_symbol]; exact axisTwo_axis_end, ?_⟩
  intro ha
  have h := ha.x0
  rw [axisTwo_symbol, axisTwo_axis_end] at h
  norm_num at h

theorem oReillyBeck_ceiling :
    (-9 / 13 : ℝ) - 3 * (3 / 13) + 3 * (3 / 13) - 4 / 13 = -1 ∧ (1 / 4 : ℝ) ≤ 4 / 13 := by
  norm_num

theorem family_W (a0 a1 a2 a3 : ℝ) :
    ((a0 - a1 - a2 + a3) - (a0 + a1 - a2 - a3) - (a0 + a1 - a2 - a3)
      + (a0 + 3 * a1 + 3 * a2 + a3)) / 4 = a2 + a3 := by ring

theorem family_Wc (a0 a1 a2 a3 : ℝ) :
    -((a0 - 3 * a1 + 3 * a2 - a3) - 3 * (a0 - a1 - a2 + a3) + 3 * (a0 + a1 - a2 - a3)
      - (a0 + 3 * a1 + 3 * a2 + a3)) / 8 = a3 := by ring

end LocalDiscreteTimeParity
end SevenGaps
end Gravity
end RecognitionPhysics
