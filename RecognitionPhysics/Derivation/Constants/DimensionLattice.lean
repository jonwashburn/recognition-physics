import RecognitionPhysics.Derivation.Constants.DimensionMatrix
import RecognitionPhysics.Derivation.Constants.Dimensions

namespace RecognitionPhysics.Derivation.Constants.DimensionLattice

open DimensionMatrix Dimensions

theorem monomial_iff (a b d L T M : ℤ) :
    cHbarGDimension a b d = (L, T, M) ↔
      2 * a = -3 * L - 5 * T + M ∧ 2 * b = L + T + M ∧ 2 * d = L + T - M := by
  simp only [cHbarGDimension, Prod.mk.injEq]
  omega

theorem integer_powers_iff (L T M : ℤ) :
    (∃ a b d : ℤ, cHbarGDimension a b d = (L, T, M)) ↔ (L + T + M) % 2 = 0 := by
  constructor
  · rintro ⟨a, b, d, h⟩
    have hb := ((monomial_iff ..).mp h).2.1
    omega
  · intro h
    refine ⟨(-3 * L - 5 * T + M) / 2, (L + T + M) / 2, (L + T - M) / 2, ?_⟩
    rw [monomial_iff]
    omega

theorem doubled_target_iff (a b d L T M : ℤ) :
    cHbarGDimension a b d = (2 * L, 2 * T, 2 * M) ↔
      a = -3 * L - 5 * T + M ∧ b = L + T + M ∧ d = L + T - M := by
  rw [monomial_iff]
  omega

theorem minimal_positive_power (L T M : ℤ) (h : (L + T + M) % 2 ≠ 0) :
    IsLeast {k : ℤ | 0 < k ∧ ∃ a b d : ℤ, cHbarGDimension a b d = (k * L, k * T, k * M)} 2 := by
  refine ⟨⟨by norm_num, -3 * L - 5 * T + M, L + T + M, L + T - M,
    (doubled_target_iff ..).mpr ⟨rfl, rfl, rfl⟩⟩, ?_⟩
  intro k hk
  rcases hk with ⟨hpos, hw⟩
  by_contra! hlt
  have he : k = 1 := by omega
  subst k
  simp only [one_mul] at hw
  exact h ((integer_powers_iff L T M).mp hw)

theorem basic_radicands (a b d : ℤ) :
    (cHbarGDimension a b d = (2, 0, 0) ↔ a = -3 ∧ b = 1 ∧ d = 1) ∧
    (cHbarGDimension a b d = (0, 2, 0) ↔ a = -5 ∧ b = 1 ∧ d = 1) ∧
    (cHbarGDimension a b d = (0, 0, 2) ↔ a = 1 ∧ b = 1 ∧ d = -1) := by
  simp only [monomial_iff]
  omega

theorem sqrt_roundtrip_iff (q : DimensionedQuantity) :
    q.sqrt.mul q.sqrt = q ↔
      0 ≤ q.value ∧ q.dim.L % 2 = 0 ∧ q.dim.T % 2 = 0 ∧ q.dim.M % 2 = 0 := by
  rcases q with ⟨x, l, t, m⟩
  have hs : Real.sqrt x * Real.sqrt x = x ↔ 0 ≤ x := by
    refine ⟨fun h => ?_, Real.mul_self_sqrt⟩
    exact h ▸ mul_self_nonneg (Real.sqrt x)
  simp only [DimensionedQuantity.sqrt, DimensionedQuantity.mul, DimensionedQuantity.mk.injEq,
    Dimension.mk.injEq, hs, and_congr_right_iff]
  intro _
  omega

theorem sqrt_fails_for_length :
    let q : DimensionedQuantity := ⟨1, dim_L⟩
    q.sqrt.mul q.sqrt ≠ q := by
  norm_num [sqrt_roundtrip_iff, dim_L]

theorem all_dimensions_have_exact_radicands (x : ℝ) (hx : 0 ≤ x) (L T M : ℤ) :
    ∃ a b d : ℤ, let dim := cHbarGDimension a b d
                 let q : DimensionedQuantity := ⟨x, dim.1, dim.2.1, dim.2.2⟩
                 q.sqrt.dim = ⟨L, T, M⟩ ∧ q.sqrt.mul q.sqrt = q := by
  refine ⟨-3 * L - 5 * T + M, L + T + M, L + T - M, ?_⟩
  rw [(doubled_target_iff _ _ _ L T M).mpr ⟨rfl, rfl, rfl⟩]
  dsimp only
  rw [sqrt_roundtrip_iff]
  simp only [DimensionedQuantity.sqrt, Dimension.mk.injEq]
  exact ⟨by omega, hx, by omega⟩

end RecognitionPhysics.Derivation.Constants.DimensionLattice
