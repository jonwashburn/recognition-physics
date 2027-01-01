import Mathlib

namespace RecognitionPhysics.Ethics.SigmaEquilibrationAsDrive

noncomputable section

structure SigmaPopulation where
  n : ℕ
  n_pos : 0 < n
  sigmas : Fin n → ℝ

def sigmaSpread (pop : SigmaPopulation) : ℝ :=
  Finset.sum Finset.univ fun i => (pop.sigmas i) ^ 2

def totalAbsSigma (pop : SigmaPopulation) : ℝ :=
  Finset.sum Finset.univ fun i => |pop.sigmas i|

structure Strategy where
  apply : {n : ℕ} → (Fin n → ℝ) → (Fin n → ℝ)

def spreadAfter (s : Strategy) (pop : SigmaPopulation) : ℝ :=
  Finset.sum Finset.univ fun i => (s.apply pop.sigmas i) ^ 2

def loveStrategy : Strategy where
  apply := fun sigmas i => sigmas i / 2

theorem halving_strategy_quarters_sigma_spread (pop : SigmaPopulation) :
    spreadAfter loveStrategy pop = sigmaSpread pop / 4 := by
  unfold spreadAfter sigmaSpread loveStrategy
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem sigmaSpread_nonneg (pop : SigmaPopulation) : 0 ≤ sigmaSpread pop :=
  Finset.sum_nonneg fun i _ => sq_nonneg _

theorem love_strategy_strictly_reduces_spread (pop : SigmaPopulation)
    (h_nonzero : ∃ i, pop.sigmas i ≠ 0) :
    spreadAfter loveStrategy pop < sigmaSpread pop := by
  rw [halving_strategy_quarters_sigma_spread]
  have h_pos : 0 < sigmaSpread pop := by
    obtain ⟨i, hi⟩ := h_nonzero
    apply Finset.sum_pos' (fun j _ => sq_nonneg (pop.sigmas j))
    refine ⟨i, Finset.mem_univ i, ?_⟩
    apply sq_pos_of_ne_zero
    exact hi
  linarith

theorem equal_sigma_pair_doubling_increases_sq_sum (σ₀ : ℝ) (hne : σ₀ ≠ 0) :
    let initial_spread := σ₀ ^ 2 + σ₀ ^ 2
    let selfish_spread := 0 ^ 2 + (2 * σ₀) ^ 2
    initial_spread < selfish_spread := by
  have h : 0 < σ₀ ^ 2 := by
    apply sq_pos_of_ne_zero
    exact hne
  show σ₀ ^ 2 + σ₀ ^ 2 < 0 ^ 2 + (2 * σ₀) ^ 2
  nlinarith [h]

end

end RecognitionPhysics.Ethics.SigmaEquilibrationAsDrive
