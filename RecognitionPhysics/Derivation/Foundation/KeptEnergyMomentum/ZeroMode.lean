import Mathlib

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum

open Filter Topology

noncomputable section

variable {n : ℕ}

theorem bath_square (μ κ c s x : ℝ) (hμ : 0 < μ) (hκ : 0 < κ) (hs : 0 ≤ s) :
    (∀ y : ℝ, x ^ 2 * (c ^ 2 / κ - c ^ 2 / (κ + μ * s)) ≤ (μ * s + κ) * y ^ 2 - 2 * c * x * y + c ^ 2 * x ^ 2 / κ) ∧
      (μ * s + κ) * (c * x / (κ + μ * s)) ^ 2 - 2 * c * x * (c * x / (κ + μ * s)) + c ^ 2 * x ^ 2 / κ =
        x ^ 2 * (c ^ 2 / κ - c ^ 2 / (κ + μ * s)) := by
  have hA : 0 < κ + μ * s := by positivity
  refine ⟨fun y => ?_, ?_⟩
  · have key : (μ * s + κ) * y ^ 2 - 2 * c * x * y + c ^ 2 * x ^ 2 / κ - x ^ 2 * (c ^ 2 / κ - c ^ 2 / (κ + μ * s)) =
        (κ + μ * s) * (y - c * x / (κ + μ * s)) ^ 2 := by
      field_simp
      ring
    nlinarith [mul_nonneg hA.le (sq_nonneg (y - c * x / (κ + μ * s)))]
  · field_simp
    ring

def bathMass (m : ℝ) (μ κ c : Fin n → ℝ) (s : ℝ) : ℝ := m + ∑ j, c j ^ 2 * μ j / (κ j * (κ j + μ j * s))

def chargeKernel (m : ℝ) (μ κ c : Fin n → ℝ) (s : ℝ) : ℝ := m * s + ∑ j, (c j ^ 2 / κ j - c j ^ 2 / (κ j + μ j * s))

theorem chargeKernel_eq (m : ℝ) (μ κ c : Fin n → ℝ) (hμ : ∀ j, 0 < μ j) (hκ : ∀ j, 0 < κ j) (s : ℝ) (hs : 0 ≤ s) :
    chargeKernel m μ κ c s = s * bathMass m μ κ c s := by
  unfold chargeKernel bathMass
  rw [mul_add, Finset.mul_sum]
  congr 1
  · ring
  · refine Finset.sum_congr rfl (fun j _ => ?_)
    have h1 : 0 < κ j := hκ j
    have h2 : 0 < κ j + μ j * s := by have := hμ j; positivity
    field_simp
    ring

theorem bathMass_pos (m : ℝ) (μ κ c : Fin n → ℝ) (hm : 0 < m) (hμ : ∀ j, 0 < μ j) (hκ : ∀ j, 0 < κ j) (s : ℝ)
    (hs : 0 ≤ s) : m ≤ bathMass m μ κ c s ∧ 0 < bathMass m μ κ c s := by
  have h : 0 ≤ ∑ j, c j ^ 2 * μ j / (κ j * (κ j + μ j * s)) := Finset.sum_nonneg (fun j _ => by
    have := hμ j; have := hκ j; positivity)
  unfold bathMass
  constructor <;> linarith

theorem response_eq (Q m : ℝ) (μ κ c : Fin n → ℝ) (hm : 0 < m) (hμ : ∀ j, 0 < μ j) (hκ : ∀ j, 0 < κ j) (s : ℝ)
    (hs : 0 < s) : Q * s / chargeKernel m μ κ c s = Q / bathMass m μ κ c s := by
  rw [chargeKernel_eq m μ κ c hμ hκ s hs.le]
  have := (bathMass_pos m μ κ c hm hμ hκ s hs.le).2
  field_simp

theorem bathMass_tendsto (m : ℝ) (μ κ c : Fin n → ℝ) (hμ : ∀ j, 0 < μ j) (hκ : ∀ j, 0 < κ j) :
    Tendsto (bathMass m μ κ c) (𝓝 0) (𝓝 (bathMass m μ κ c 0)) := by
  unfold bathMass
  refine tendsto_const_nhds.add (tendsto_finset_sum _ (fun j _ => ?_))
  have h1 := hμ j
  have h2 := hκ j
  have hne : κ j * (κ j + μ j * 0) ≠ 0 := by rw [mul_zero, add_zero]; positivity
  have hc : ContinuousAt (fun s : ℝ => c j ^ 2 * μ j / (κ j * (κ j + μ j * s))) 0 :=
    ContinuousAt.div (by fun_prop) (by fun_prop) hne
  exact hc.tendsto

theorem zero_mode_response (Q m : ℝ) (μ κ c : Fin n → ℝ) (hQ : 0 < Q) (hm : 0 < m) (hμ : ∀ j, 0 < μ j)
    (hκ : ∀ j, 0 < κ j) :
    Tendsto (fun s => Q * s / chargeKernel m μ κ c s) (𝓝[>] 0) (𝓝 (Q / bathMass m μ κ c 0)) ∧
      0 < Q / bathMass m μ κ c 0 ∧ Q / bathMass m μ κ c 0 ≤ Q / m ∧
      bathMass m μ κ c 0 = m + ∑ j, c j ^ 2 * μ j / κ j ^ 2 := by
  have hM := bathMass_pos m μ κ c hm hμ hκ 0 le_rfl
  refine ⟨?_, div_pos hQ hM.2, div_le_div_of_nonneg_left hQ.le hm hM.1, ?_⟩
  · have hc : Tendsto (bathMass m μ κ c) (𝓝[>] 0) (𝓝 (bathMass m μ κ c 0)) :=
      (bathMass_tendsto m μ κ c hμ hκ).mono_left nhdsWithin_le_nhds
    have h := (tendsto_const_nhds (x := Q)).div hc hM.2.ne'
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (response_eq Q m μ κ c hm hμ hκ s hs).symm
  · unfold bathMass
    congr 1
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [mul_zero, add_zero]
    ring

theorem zero_mode_weights_fill (Q m t : ℝ) (hQ : 0 < Q) (hm : 0 < m) (ht : 0 < t) (htm : t ≤ Q / m) :
    ∃ c : Fin 1 → ℝ, Q / bathMass m (fun _ => 1) (fun _ => 1) c 0 = t := by
  have hQt : m ≤ Q / t := by
    rw [le_div_iff₀ ht]
    rw [le_div_iff₀ hm] at htm
    linarith
  refine ⟨fun _ => Real.sqrt (Q / t - m), ?_⟩
  unfold bathMass
  rw [Fin.sum_univ_one, Real.sq_sqrt (by linarith)]
  rw [show m + (Q / t - m) * 1 / (1 * (1 + 1 * 0)) = Q / t by ring]
  field_simp

theorem te_zero_mode_reflects (k P0 : ℝ) (hk : 0 < k) (hP : 0 < P0) :
    (k - Real.sqrt (k ^ 2 + P0)) / (k + Real.sqrt (k ^ 2 + P0)) < 0 ∧
      -1 < (k - Real.sqrt (k ^ 2 + P0)) / (k + Real.sqrt (k ^ 2 + P0)) := by
  have hs : k < Real.sqrt (k ^ 2 + P0) := by
    rw [show k = Real.sqrt (k ^ 2) from (Real.sqrt_sq hk.le).symm]
    rw [Real.sqrt_sq hk.le]
    exact Real.lt_sqrt_of_sq_lt (by linarith)
  have hden : 0 < k + Real.sqrt (k ^ 2 + P0) := by linarith
  refine ⟨div_neg_of_neg_of_pos (by linarith) hden, ?_⟩
  rw [lt_div_iff₀ hden]
  linarith

theorem drude_zero_mode (ωp γ : ℝ) (hγ : 0 < γ) :
    Tendsto (fun s : ℝ => ωp ^ 2 * Real.sqrt s / (Real.sqrt s + γ)) (𝓝[>] 0) (𝓝 0) := by
  have hc : ContinuousAt (fun s : ℝ => ωp ^ 2 * Real.sqrt s / (Real.sqrt s + γ)) 0 := by
    refine ContinuousAt.div (continuousAt_const.mul Real.continuous_sqrt.continuousAt)
      (Real.continuous_sqrt.continuousAt.add continuousAt_const) ?_
    rw [Real.sqrt_zero, zero_add]
    exact hγ.ne'
  have h := hc.tendsto
  rw [Real.sqrt_zero, mul_zero, zero_div] at h
  exact h.mono_left nhdsWithin_le_nhds

end

end RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum
