import RecognitionPhysics.Derivation.Constants.AlphaGenesis.ResponseWeights
import Mathlib
import RecognitionPhysics.Derivation.Constants
import RecognitionPhysics.Derivation.Constants.GapWeight.Formula

namespace RecognitionPhysics.Derivation
namespace Constants
namespace AlphaGenesis

noncomputable section

theorem pos_root_eq_phi {r : ℝ} (hr : 0 < r) (hsq : r ^ 2 = r + 1) :
    r = Constants.phi := by
  have h5 : (2 * r - 1) ^ 2 = 5 := by nlinarith [hsq]
  have hge : 0 ≤ 2 * r - 1 := by
    by_contra hneg
    push_neg at hneg
    have h2 : (2 * r - 1 + 1) * (1 - (2 * r - 1)) = 1 - (2 * r - 1) ^ 2 := by ring
    have h3 : 0 < (2 * r - 1 + 1) * (1 - (2 * r - 1)) := by
      apply mul_pos
      · linarith
      · linarith
    rw [h2, h5] at h3
    norm_num at h3
  have hsqrt : Real.sqrt 5 = 2 * r - 1 := by
    rw [show (5 : ℝ) = (2 * r - 1) ^ 2 from h5.symm]
    exact Real.sqrt_sq hge
  have hphi : Constants.phi = (1 + Real.sqrt 5) / 2 := rfl
  rw [hphi, hsqrt]
  ring

structure EightTickLadder where

  u : ℕ → ℝ

  base : u 0 = 1

  ratio : ℝ

  ratio_pos : 0 < ratio

  step : ∀ n, u (n + 1) = ratio * u n

  self_similar : ratio ^ 2 = ratio + 1

namespace EightTickLadder

theorem ratio_eq_phi (L : EightTickLadder) : L.ratio = Constants.phi :=
  pos_root_eq_phi L.ratio_pos L.self_similar

theorem pattern_forced (L : EightTickLadder) : ∀ n, L.u n = Constants.phi ^ n := by
  intro n
  induction n with
  | zero => simpa using L.base
  | succ k ih =>
      rw [L.step k, ih, L.ratio_eq_phi]
      ring

end EightTickLadder

def canonicalLadder : EightTickLadder where
  u := fun n => Constants.phi ^ n
  base := by norm_num
  ratio := Constants.phi
  ratio_pos := Constants.phi_pos
  step := fun n => by ring
  self_similar := Constants.phi_sq_eq

theorem phiPattern_is_forced (L : EightTickLadder) (t : Fin 8) :
    GapWeight.phiPattern t = L.u t.val := by
  rw [L.pattern_forced]
  rfl

theorem pattern_mul_forced_measure (t : Fin 8) :
    GapWeight.phiPattern t * ResponseWeights.latticeWeight t.val = 1 := by
  show Constants.phi ^ t.val * (1 / Constants.phi) ^ t.val = 1
  rw [one_div, ← mul_pow, mul_inv_cancel₀ Constants.phi_ne_zero, one_pow]

theorem geometricWeight_eq_sin_mul_forced_measure (k : Fin 8) (hk : ¬ k.val = 0) :
    GapWeight.geometricWeight k =
      (Real.sin ((k.val : ℝ) * Real.pi / 8)) ^ 2 *
        ResponseWeights.latticeWeight k.val := by
  simp only [GapWeight.geometricWeight, if_neg hk]
  show (Real.sin ((k.val : ℝ) * Real.pi / 8)) ^ 2 * Constants.phi ^ (-(k.val : ℤ)) =
    (Real.sin ((k.val : ℝ) * Real.pi / 8)) ^ 2 * (1 / Constants.phi) ^ k.val
  congr 1
  rw [zpow_neg, zpow_natCast, one_div, inv_pow]

structure PatternForcingCert : Prop where
  ladder_phi : ∀ (L : EightTickLadder) (n : ℕ), L.u n = Constants.phi ^ n
  gapweight_is_ladder : ∀ (L : EightTickLadder) (t : Fin 8),
    GapWeight.phiPattern t = L.u t.val
  reciprocal : ∀ t : Fin 8,
    GapWeight.phiPattern t * ResponseWeights.latticeWeight t.val = 1
  envelope : ∀ k : Fin 8, ¬ k.val = 0 →
    GapWeight.geometricWeight k =
      (Real.sin ((k.val : ℝ) * Real.pi / 8)) ^ 2 *
        ResponseWeights.latticeWeight k.val

theorem PatternForcingCert.verified_any : PatternForcingCert where
  ladder_phi := fun L n => L.pattern_forced n
  gapweight_is_ladder := fun L t => phiPattern_is_forced L t
  reciprocal := pattern_mul_forced_measure
  envelope := geometricWeight_eq_sin_mul_forced_measure

end

end AlphaGenesis
end Constants
end RecognitionPhysics.Derivation
