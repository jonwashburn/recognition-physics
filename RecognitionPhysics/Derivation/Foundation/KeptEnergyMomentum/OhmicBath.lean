import Mathlib
import RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum.ZeroMode

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum

open Filter Topology

noncomputable section

variable {n : ℕ}

def ohmicStiff (Δ : ℝ) (j : Fin n) : ℝ := (((j : ℕ) : ℝ) + 1) ^ 2 * Δ ^ 2

def ohmicCouple (m γ Δ : ℝ) (j : Fin n) : ℝ := Real.sqrt (2 / Real.pi * m * γ * Δ) * ((((j : ℕ) : ℝ) + 1) * Δ)

theorem ohmic_term (m γ Δ : ℝ) (hm : 0 < m) (hγ : 0 ≤ γ) (hΔ : 0 < Δ) (j : Fin n) :
    ohmicCouple m γ Δ j ^ 2 * 1 / (ohmicStiff Δ j * (ohmicStiff Δ j + 1 * 0)) =
      2 / Real.pi * (m * γ / Δ) * (1 / ((((j : ℕ) : ℝ) + 1) ^ 2)) := by
  unfold ohmicCouple ohmicStiff
  have hp : 0 ≤ 2 / Real.pi * m * γ * Δ := by have := Real.pi_pos; positivity
  have hj : 0 < (((j : ℕ) : ℝ) + 1) := by positivity
  rw [mul_pow, Real.sq_sqrt hp]
  field_simp
  ring

theorem zeta_two_partial (n : ℕ) : ∑ j : Fin n, 1 / ((((j : ℕ) : ℝ) + 1) ^ 2) ≤ Real.pi ^ 2 / 6 := by
  have h := hasSum_zeta_two
  have hs : ∑ j ∈ Finset.range (n + 1), 1 / ((j : ℝ) ^ 2) ≤ Real.pi ^ 2 / 6 :=
    sum_le_hasSum (Finset.range (n + 1)) (fun i _ => by positivity) h
  rw [Finset.sum_range_succ'] at hs
  rw [Fin.sum_univ_eq_sum_range (fun j => 1 / (((j : ℝ) + 1) ^ 2))]
  push_cast at hs
  have h0 : (1 : ℝ) / ((0 : ℕ) : ℝ) ^ 2 = 0 := by simp
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero, add_zero] at hs
  linarith

theorem zeta_two_first (n : ℕ) (hn : 0 < n) : 1 ≤ ∑ j : Fin n, 1 / ((((j : ℕ) : ℝ) + 1) ^ 2) := by
  calc (1 : ℝ) = 1 / ((((⟨0, hn⟩ : Fin n) : ℕ) : ℝ) + 1) ^ 2 := by simp
    _ ≤ ∑ j : Fin n, 1 / ((((j : ℕ) : ℝ) + 1) ^ 2) :=
      Finset.single_le_sum (f := fun j : Fin n => 1 / ((((j : ℕ) : ℝ) + 1) ^ 2)) (fun j _ => by positivity)
        (Finset.mem_univ _)

theorem ohmic_mass_bounds (m γ Δ : ℝ) (hm : 0 < m) (hγ : 0 ≤ γ) (hΔ : 0 < Δ) (hn : 0 < n) :
    m * (1 + 2 / Real.pi * (γ / Δ)) ≤ bathMass m (fun _ : Fin n => 1) (ohmicStiff Δ) (ohmicCouple m γ Δ) 0 ∧
      bathMass m (fun _ : Fin n => 1) (ohmicStiff Δ) (ohmicCouple m γ Δ) 0 ≤ m * (1 + Real.pi / 3 * (γ / Δ)) := by
  unfold bathMass
  simp only [ohmic_term m γ Δ hm hγ hΔ]
  rw [← Finset.mul_sum]
  have hA : 0 ≤ 2 / Real.pi * (m * γ / Δ) := by have := Real.pi_pos; positivity
  have h1 := zeta_two_first n hn
  have h2 := zeta_two_partial n
  have hpi : 0 < Real.pi := Real.pi_pos
  constructor
  · have := mul_le_mul_of_nonneg_left h1 hA
    have e : m * (1 + 2 / Real.pi * (γ / Δ)) = m + 2 / Real.pi * (m * γ / Δ) * 1 := by ring
    rw [e]
    linarith
  · have := mul_le_mul_of_nonneg_left h2 hA
    have e : 2 / Real.pi * (m * γ / Δ) * (Real.pi ^ 2 / 6) = m * (Real.pi / 3 * (γ / Δ)) := by field_simp; ring
    rw [e] at this
    linarith

theorem ohmic_zero_mode_bounds (Q m γ Δ : ℝ) (hQ : 0 < Q) (hm : 0 < m) (hγ : 0 ≤ γ) (hΔ : 0 < Δ) (hn : 0 < n) :
    Q / m / (1 + Real.pi / 3 * (γ / Δ)) ≤ Q / bathMass m (fun _ : Fin n => 1) (ohmicStiff Δ) (ohmicCouple m γ Δ) 0 ∧
      Q / bathMass m (fun _ : Fin n => 1) (ohmicStiff Δ) (ohmicCouple m γ Δ) 0 ≤ Q / m / (1 + 2 / Real.pi * (γ / Δ)) := by
  obtain ⟨h1, h2⟩ := ohmic_mass_bounds (n := n) m γ Δ hm hγ hΔ hn
  have hpi : 0 < Real.pi := Real.pi_pos
  have ha : 0 < 1 + 2 / Real.pi * (γ / Δ) := by positivity
  have hb : 0 < 1 + Real.pi / 3 * (γ / Δ) := by positivity
  rw [div_div, div_div]
  have hM := bathMass_pos m (fun _ : Fin n => 1) (ohmicStiff Δ) (ohmicCouple m γ Δ) hm (fun _ => one_pos)
    (fun j => by unfold ohmicStiff; positivity) 0 le_rfl
  exact ⟨div_le_div_of_nonneg_left hQ.le hM.2 h2, div_le_div_of_nonneg_left hQ.le (by positivity) h1⟩

theorem ohmic_drude_limit (Q m γ : ℝ) (hQ : 0 < Q) (hm : 0 < m) (hγ : 0 < γ) (hn : 0 < n) :
    Tendsto (fun Δ => Q / bathMass m (fun _ : Fin n => 1) (ohmicStiff Δ) (ohmicCouple m γ Δ) 0) (𝓝[>] 0) (𝓝 0) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hup : Tendsto (fun Δ : ℝ => Q / m * (Real.pi / (2 * γ)) * Δ) (𝓝[>] 0) (𝓝 0) := by
    have h := ((continuous_const.mul continuous_id).tendsto (0 : ℝ) : Tendsto (fun Δ : ℝ => Q / m * (Real.pi / (2 * γ)) * id Δ)
      (𝓝 0) (𝓝 (Q / m * (Real.pi / (2 * γ)) * id 0)))
    simp only [id, mul_zero] at h
    exact tendsto_nhdsWithin_of_tendsto_nhds h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with Δ hΔ
    exact div_nonneg hQ.le (bathMass_pos m _ _ _ hm (fun _ => one_pos) (fun j => by unfold ohmicStiff; have : (0 : ℝ) < Δ := hΔ; positivity) 0 le_rfl).2.le
  · filter_upwards [self_mem_nhdsWithin] with Δ hΔ
    have hΔ0 : (0 : ℝ) < Δ := hΔ
    have h := (ohmic_zero_mode_bounds (n := n) Q m γ Δ hQ hm hγ.le hΔ0 hn).2
    refine h.trans ?_
    have hq : 0 ≤ Q / m := (div_pos hQ hm).le
    have ha : 2 / Real.pi * (γ / Δ) ≤ 1 + 2 / Real.pi * (γ / Δ) := by linarith
    have hpos : 0 < 2 / Real.pi * (γ / Δ) := by positivity
    calc Q / m / (1 + 2 / Real.pi * (γ / Δ)) ≤ Q / m / (2 / Real.pi * (γ / Δ)) := div_le_div_of_nonneg_left hq hpos ha
      _ = Q / m * (Real.pi / (2 * γ)) * Δ := by field_simp

theorem ohmic_plasma_limit (Q m γ : ℝ) (hQ : 0 < Q) (hm : 0 < m) (hγ : 0 ≤ γ) (hn : 0 < n) :
    Tendsto (fun Δ => Q / bathMass m (fun _ : Fin n => 1) (ohmicStiff Δ) (ohmicCouple m γ Δ) 0) atTop (𝓝 (Q / m)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hlow : Tendsto (fun Δ : ℝ => Q / m / (1 + Real.pi / 3 * (γ / Δ))) atTop (𝓝 (Q / m)) := by
    have h1 : Tendsto (fun Δ : ℝ => γ / Δ) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    have h2 := (h1.const_mul (Real.pi / 3)).const_add 1
    rw [mul_zero, add_zero] at h2
    have h3 := (tendsto_const_nhds (x := Q / m)).div h2 one_ne_zero
    rwa [div_one] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with Δ hΔ
    exact (ohmic_zero_mode_bounds (n := n) Q m γ Δ hQ hm hγ hΔ hn).1
  · filter_upwards [eventually_gt_atTop 0] with Δ hΔ
    have hM := bathMass_pos m (fun _ : Fin n => 1) (ohmicStiff Δ) (ohmicCouple m γ Δ) hm (fun _ => one_pos)
      (fun j => by unfold ohmicStiff; positivity) 0 le_rfl
    exact div_le_div_of_nonneg_left hQ.le hm hM.1

theorem te_zero_mode_small (k P0 : ℝ) (hk : 0 < k) (hP : 0 ≤ P0) :
    |(k - Real.sqrt (k ^ 2 + P0)) / (k + Real.sqrt (k ^ 2 + P0))| ≤ P0 / (4 * k ^ 2) := by
  have hr2 : Real.sqrt (k ^ 2 + P0) ^ 2 = k ^ 2 + P0 := Real.sq_sqrt (by positivity)
  have hr : k ≤ Real.sqrt (k ^ 2 + P0) := by
    have := Real.sqrt_le_sqrt (show k ^ 2 ≤ k ^ 2 + P0 by linarith)
    rwa [Real.sqrt_sq hk.le] at this
  have hden : 0 < k + Real.sqrt (k ^ 2 + P0) := by linarith
  rw [abs_div, abs_of_nonpos (by linarith), abs_of_pos hden, div_le_div_iff₀ hden (by positivity)]
  have h1 : 0 ≤ Real.sqrt (k ^ 2 + P0) - k := by linarith
  have h2 : 4 * k ^ 2 ≤ (k + Real.sqrt (k ^ 2 + P0)) ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h2 h1]

theorem ohmic_te_zero_mode (Q m γ Δ k : ℝ) (hQ : 0 < Q) (hm : 0 < m) (hγ : 0 ≤ γ) (hΔ : 0 < Δ) (hk : 0 < k) (hn : 0 < n) :
    |(k - Real.sqrt (k ^ 2 + Q / bathMass m (fun _ : Fin n => 1) (ohmicStiff Δ) (ohmicCouple m γ Δ) 0)) /
        (k + Real.sqrt (k ^ 2 + Q / bathMass m (fun _ : Fin n => 1) (ohmicStiff Δ) (ohmicCouple m γ Δ) 0))| ≤
      Q / m / (1 + 2 / Real.pi * (γ / Δ)) / (4 * k ^ 2) := by
  have hM := bathMass_pos m (fun _ : Fin n => 1) (ohmicStiff Δ) (ohmicCouple m γ Δ) hm (fun _ => one_pos)
    (fun j => by unfold ohmicStiff; positivity) 0 le_rfl
  have hP : 0 ≤ Q / bathMass m (fun _ : Fin n => 1) (ohmicStiff Δ) (ohmicCouple m γ Δ) 0 := (div_pos hQ hM.2).le
  refine (te_zero_mode_small k _ hk hP).trans ?_
  exact div_le_div_of_nonneg_right (ohmic_zero_mode_bounds (n := n) Q m γ Δ hQ hm hγ hΔ hn).2 (by positivity)

end

end RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum
