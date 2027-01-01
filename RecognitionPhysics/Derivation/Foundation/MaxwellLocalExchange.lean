import Mathlib

/-!
# Axis constraints on a response

The witness gives an example on three axes. The restrictions
on admissible responses are part of the hypotheses.
-/

namespace RecognitionPhysics.Derivation.Foundation.MaxwellLocalExchange

open Filter
open scoped Topology

noncomputable section

abbrev Response (D : ℕ) := Fin D → Fin D → Fin D → ℂ

def AxisCompatible {D : ℕ} (R : Response D) : Prop :=
  ∀ a b i j, b ≠ a → i ≠ a → j ≠ a → R b i j = 0

def NonzeroResponse {D : ℕ} (R : Response D) : Prop :=
  ∃ b i j, R b i j ≠ 0

def ForwardAxisCompatible {D : ℕ} (T : Response D) : Prop :=
  ∀ a i j, i = a ∨ j = a → T a i j = 0

def ZeroDiagonal {D : ℕ} (T : Response D) : Prop :=
  ∀ b i, T b i i = 0

private theorem axis_outside_three {D : ℕ} (hD : 4 ≤ D)
    (b i j : Fin D) : ∃ a : Fin D, b ≠ a ∧ i ≠ a ∧ j ≠ a := by
  have hc : ({b, i, j} : Finset (Fin D)).card <
      (Finset.univ : Finset (Fin D)).card := by
    have hh : ({b, i, j} : Finset (Fin D)).card ≤ 3 := Finset.card_le_three
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
  exact ⟨a, Ne.symm ha.1, Ne.symm ha.2.1, Ne.symm ha.2.2⟩

theorem response_eq_zero_of_four_le {D : ℕ} (hD : 4 ≤ D)
    (R : Response D) (hR : AxisCompatible R) : R = 0 := by
  funext b i j
  obtain ⟨a, hb, hi, hj⟩ := axis_outside_three hD b i j
  exact hR a b i j hb hi hj

theorem dimension_eq_three {D : ℕ} (hD : 3 ≤ D)
    (R : Response D) (hR : AxisCompatible R) (hne : NonzeroResponse R) :
    D = 3 := by
  by_contra h
  have hfour : 4 ≤ D := by omega
  obtain ⟨b, i, j, hbij⟩ := hne
  have hz := congrFun (congrFun (congrFun
    (response_eq_zero_of_four_le hfour R hR) b) i) j
  exact hbij hz

theorem forward_response_eq_zero_two (T : Response 2)
    (hT : ForwardAxisCompatible T) (hd : ZeroDiagonal T) : T = 0 := by
  funext b i j
  by_cases hij : i = j
  · subst j
    exact hd b i
  · have h : i = b ∨ j = b := by
      fin_cases b <;> fin_cases i <;> fin_cases j <;>
        simp_all only [not_true_eq_false, false_or, true_or]
    exact hT b i j h

theorem dimension_eq_three_two_way {D : ℕ} (hD : 2 ≤ D)
    (R T : Response D) (hR : AxisCompatible R)
    (hT : ForwardAxisCompatible T) (hd : ZeroDiagonal T)
    (hneR : NonzeroResponse R) (hneT : NonzeroResponse T) : D = 3 := by
  by_cases hthree : 3 ≤ D
  · exact dimension_eq_three hthree R hR hneR
  · have htwo : D = 2 := by omega
    subst D
    obtain ⟨b, i, j, hbij⟩ := hneT
    have hz := congrFun (congrFun (congrFun
      (forward_response_eq_zero_two T hT hd) b) i) j
    exact (hbij hz).elim

theorem axisCompatible_of_ray_limits {D : ℕ}
    (R : Fin D → ℕ → Response D) (R0 : Response D)
    (hlim : ∀ a b i j,
      Tendsto (fun n => R a n b i j) atTop (𝓝 (R0 b i j)))
    (hGauss : ∀ a n b i j, b ≠ a → i ≠ a → j ≠ a →
      R a n b i j = 0) : AxisCompatible R0 := by
  intro a b i j hb hi hj
  have hz : Tendsto (fun n => R a n b i j) atTop (𝓝 (0 : ℂ)) := by
    have heq : (fun n => R a n b i j) = fun _ : ℕ => (0 : ℂ) := by
      funext n
      exact hGauss a n b i j hb hi hj
    rw [heq]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique (hlim a b i j) hz

theorem infrared_response_eq_zero {D : ℕ} (hD : 4 ≤ D)
    (R : Fin D → ℕ → Response D) (R0 : Response D)
    (hlim : ∀ a b i j,
      Tendsto (fun n => R a n b i j) atTop (𝓝 (R0 b i j)))
    (hGauss : ∀ a n b i j, b ≠ a → i ≠ a → j ≠ a →
      R a n b i j = 0) : R0 = 0 :=
  response_eq_zero_of_four_le hD R0 (axisCompatible_of_ray_limits R R0 hlim hGauss)

theorem infrared_response_norm_tendsto_zero {D : ℕ} (hD : 4 ≤ D)
    (R : Fin D → ℕ → Response D) (R0 : Response D)
    (hlim : ∀ a b i j,
      Tendsto (fun n => R a n b i j) atTop (𝓝 (R0 b i j)))
    (hGauss : ∀ a n b i j, b ≠ a → i ≠ a → j ≠ a →
      R a n b i j = 0) (a : Fin D) :
    Tendsto (fun n => ‖R a n‖) atTop (𝓝 0) := by
  have hz : R0 = 0 := infrared_response_eq_zero hD R R0 hlim hGauss
  have ht : Tendsto (R a) atTop (𝓝 R0) :=
    tendsto_pi_nhds.mpr (fun b => tendsto_pi_nhds.mpr (fun i =>
      tendsto_pi_nhds.mpr (fun j => hlim a b i j)))
  simpa only [hz, norm_zero] using ht.norm

theorem dimension_eq_three_of_ray_limits {D : ℕ} (hD : 3 ≤ D)
    (R : Fin D → ℕ → Response D) (R0 : Response D)
    (hlim : ∀ a b i j,
      Tendsto (fun n => R a n b i j) atTop (𝓝 (R0 b i j)))
    (hGauss : ∀ a n b i j, b ≠ a → i ≠ a → j ≠ a →
      R a n b i j = 0) (hne : NonzeroResponse R0) : D = 3 :=
  dimension_eq_three hD R0 (axisCompatible_of_ray_limits R R0 hlim hGauss) hne

theorem dimension_eq_three_two_way_limits {D : ℕ} (hD : 2 ≤ D)
    (R T : Fin D → ℕ → Response D) (R0 T0 : Response D)
    (hlimR : ∀ a b i j,
      Tendsto (fun n => R a n b i j) atTop (𝓝 (R0 b i j)))
    (hlimT : ∀ a b i j,
      Tendsto (fun n => T a n b i j) atTop (𝓝 (T0 b i j)))
    (hR : ∀ a n b i j, b ≠ a → i ≠ a → j ≠ a → R a n b i j = 0)
    (hT : ∀ a n i j, i = a ∨ j = a → T a n a i j = 0)
    (hd : ZeroDiagonal T0) (hneR : NonzeroResponse R0)
    (hneT : NonzeroResponse T0) : D = 3 := by
  have hT0 : ForwardAxisCompatible T0 := by
    intro a i j hij
    have heq : (fun n => T a n a i j) = fun _ : ℕ => (0 : ℂ) := by
      funext n
      exact hT a n i j hij
    have hz : Tendsto (fun n => T a n a i j) atTop (𝓝 (0 : ℂ)) := by
      rw [heq]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique (hlimT a a i j) hz
  exact dimension_eq_three_two_way hD R0 T0
    (axisCompatible_of_ray_limits R R0 hlimR hR) hT0 hd hneR hneT

def hodgeThree : Response 3 := fun b i j =>
  if (b = 0 ∧ i = 1 ∧ j = 2) ∨ (b = 1 ∧ i = 2 ∧ j = 0) ∨
      (b = 2 ∧ i = 0 ∧ j = 1) then 1
  else if (b = 0 ∧ i = 2 ∧ j = 1) ∨ (b = 1 ∧ i = 0 ∧ j = 2) ∨
      (b = 2 ∧ i = 1 ∧ j = 0) then -1 else 0

theorem hodgeThree_compatible : AxisCompatible hodgeThree := by
  intro a b i j hb hi hj
  fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;>
    norm_num [hodgeThree, Fin.ext_iff] at *

theorem hodgeThree_nonzero : NonzeroResponse hodgeThree := by
  refine ⟨0, 1, 2, ?_⟩
  norm_num [hodgeThree]

theorem hodgeThree_forward_compatible : ForwardAxisCompatible hodgeThree := by
  intro a i j h
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    norm_num [hodgeThree, Fin.ext_iff] at *

theorem hodgeThree_zeroDiagonal : ZeroDiagonal hodgeThree := by
  intro b i
  fin_cases b <;> fin_cases i <;> norm_num [hodgeThree, Fin.ext_iff]

theorem three_dimensional_witness :
    ∃ R : Response 3, AxisCompatible R ∧ NonzeroResponse R :=
  ⟨hodgeThree, hodgeThree_compatible, hodgeThree_nonzero⟩

theorem reciprocal_three_dimensional_witness :
    ∃ R T : Response 3, AxisCompatible R ∧ ForwardAxisCompatible T ∧
      ZeroDiagonal T ∧ NonzeroResponse R ∧ NonzeroResponse T :=
  ⟨hodgeThree, hodgeThree, hodgeThree_compatible, hodgeThree_forward_compatible,
    hodgeThree_zeroDiagonal, hodgeThree_nonzero, hodgeThree_nonzero⟩

end
end RecognitionPhysics.Derivation.Foundation.MaxwellLocalExchange
