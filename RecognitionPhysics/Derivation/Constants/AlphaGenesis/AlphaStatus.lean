import RecognitionPhysics.Derivation.Constants.AlphaGenesis.KappaGammaIrreducibility

namespace RecognitionPhysics.Derivation
namespace Constants
namespace AlphaGenesis
namespace AlphaStatus

open Real (pi log)

noncomputable section

theorem log_phi_pos : 0 < log phi := Real.log_pos Constants.one_lt_phi

def alphaInvKinematic : ℝ := 4 * pi * phi ^ 5 - 5 * log phi

private theorem four_pi_gt : (12.566368 : ℝ) < 4 * pi := by
  have := Real.pi_gt_d6
  linarith

private theorem four_pi_lt : 4 * pi < (12.566372 : ℝ) := by
  have := Real.pi_lt_d6
  linarith

def dynamicalResidue : ℝ := 1 / (4 * pi)

theorem dynamicalResidue_bounds :
    (0.0795 : ℝ) < dynamicalResidue ∧ dynamicalResidue < (0.0796 : ℝ) := by
  have hlo := four_pi_gt
  have hhi := four_pi_lt
  have hpos : (0 : ℝ) < 4 * pi := by linarith
  unfold dynamicalResidue
  constructor
  · rw [lt_div_iff₀ hpos]; linarith
  · rw [div_lt_iff₀ hpos]; linarith

def alphaInvSharpCandidate : ℝ := alphaInvKinematic + dynamicalResidue

def alphaInvWitness : ℝ := alphaInv

theorem alphaInvWitness_eq_kappa_one :
    alphaInvWitness = KappaGamma.alphaInvK 1 := by
  unfold alphaInvWitness
  exact (KappaGamma.alphaInvK_one).symm

theorem band_selects_no_coupling (t : ℝ) (hlo : (137.030 : ℝ) < t) :
    ∃ κ : ℝ, 0 < κ ∧ KappaGamma.ForcedClosure κ ∧ KappaGamma.alphaInvK κ = t :=
  KappaGamma.alphaInv_irreducible_under_closure t (by linarith)

theorem alpha_is_a_boundary_datum :
    ¬ KappaGamma.Pins KappaGamma.ForcedClosure KappaGamma.alphaInvK ∧
    ∀ {P : ℝ → Prop}, (∀ κ κ', P κ ↔ P κ') → (∃ κ, P κ) →
      ¬ KappaGamma.Pins P KappaGamma.alphaInvK :=
  ⟨KappaGamma.alpha_not_pinned_by_forcedClosure,
   fun hconst hsat => KappaGamma.kappa_blind_closure_cannot_pin hconst hsat⟩

theorem retired_seed_count_is_not_the_gauge_count :
    (11 : ℕ) ≠ U1Normalization.cube_cycle_rank := by
  rw [U1Normalization.cube_cycle_rank_eq_5]
  norm_num

end

end AlphaStatus
end AlphaGenesis
end Constants
end RecognitionPhysics.Derivation
