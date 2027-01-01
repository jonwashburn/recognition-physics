import RecognitionPhysics.Derivation.Constants.AlphaGenesis.SeedSeam

namespace RecognitionPhysics.Derivation
namespace Constants
namespace AlphaGenesis
namespace SeedMeasureTwoEdgeLipschitz

open SeedSeam

noncomputable section

theorem seed_measure_two_edge_lipschitz (d : Edge → ℕ) (mu : Edge → ℝ)
    (h : SeedMeasureSpec d mu)
    (e f : Edge) (k : ℕ) (hk : d e ≤ d f) (hgap : d f - d e ≤ k) :
    |mu e - mu f| ≤ 1 - (1 / Constants.phi) ^ k := by
  have he := seedMeasureSpec_forced h e
  have hf := seedMeasureSpec_forced h f
  rw [he, hf]
  unfold seedMeasure
  set rho : ℝ := 1 / Constants.phi
  have hrho_pos : 0 < rho := by
    dsimp [rho]
    exact div_pos one_pos Constants.phi_pos
  have hrho_lt : rho < 1 := by
    dsimp [rho]
    rw [div_lt_one Constants.phi_pos]
    exact Constants.one_lt_phi
  have hrho_le : rho ≤ 1 := le_of_lt hrho_lt
  set m := d e
  set n := d f
  have hmn : m ≤ n := hk
  have hgap' : n - m ≤ k := hgap
  have hLw_m : ResponseWeights.latticeWeight m = rho ^ m := by
    unfold ResponseWeights.latticeWeight; rfl
  have hLw_n : ResponseWeights.latticeWeight n = rho ^ n := by
    unfold ResponseWeights.latticeWeight; rfl
  have hmono : rho ^ n ≤ rho ^ m :=
    pow_le_pow_of_le_one hrho_pos.le hrho_le hmn
  have habs :
      |ResponseWeights.latticeWeight m - ResponseWeights.latticeWeight n| =
        ResponseWeights.latticeWeight m - ResponseWeights.latticeWeight n := by
    rw [hLw_m, hLw_n, abs_of_nonneg (sub_nonneg.mpr hmono)]
  have hfactor :
      ResponseWeights.latticeWeight m - ResponseWeights.latticeWeight n =
        rho ^ m * (1 - rho ^ (n - m)) := by
    rw [hLw_m, hLw_n]
    have hnm : rho ^ n = rho ^ m * rho ^ (n - m) := by
      rw [← pow_add, Nat.add_sub_of_le hmn]
    rw [hnm]
    ring
  have hpow_le : rho ^ m ≤ 1 := pow_le_one₀ hrho_pos.le hrho_le
  have hgap_pow : rho ^ k ≤ rho ^ (n - m) :=
    pow_le_pow_of_le_one hrho_pos.le hrho_le hgap'
  have hone_sub : 1 - rho ^ (n - m) ≤ 1 - rho ^ k := by linarith
  have hnonneg_gap : 0 ≤ 1 - rho ^ (n - m) := by
    have : rho ^ (n - m) ≤ 1 := pow_le_one₀ hrho_pos.le hrho_le
    linarith
  calc
    |ResponseWeights.latticeWeight m - ResponseWeights.latticeWeight n|
        = ResponseWeights.latticeWeight m - ResponseWeights.latticeWeight n := habs
    _ = rho ^ m * (1 - rho ^ (n - m)) := hfactor
    _ ≤ 1 * (1 - rho ^ (n - m)) :=
      mul_le_mul_of_nonneg_right hpow_le hnonneg_gap
    _ = 1 - rho ^ (n - m) := one_mul _
    _ ≤ 1 - rho ^ k := hone_sub
    _ = 1 - (1 / Constants.phi) ^ k := by rfl

end

end SeedMeasureTwoEdgeLipschitz
end AlphaGenesis
end Constants
end RecognitionPhysics.Derivation
