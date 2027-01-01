import Mathlib
import RecognitionPhysics.Forcing.ThreeDimensions

/-!
# Dimensions selected by linking and by binary counts

The linking test uses an embedded circle in the sphere and the
first singular homology of its complement with integer coefficients.
The topology is proved in RecognitionPhysics.Forcing.ThreeDimensions.

The independent arithmetic test asks for exactly eight binary
configurations. This condition also determines the dimension. The
least common multiple calculation takes periods 8 and 45 as inputs.
Applying either test to physical space requires the corresponding
physical assumption.
-/

namespace RecognitionPhysics.Derivation
namespace Foundation
namespace DimensionForcing

open Real

abbrev Dimension := ℕ

def eight_tick : ℕ := 8

def gap_45 : ℕ := 45

def sync_period : ℕ := Nat.lcm eight_tick gap_45

theorem sync_period_eq_360 : sync_period = 360 := by
  unfold sync_period eight_tick gap_45; rfl

def EightTickFromDimension (D : Dimension) : ℕ := 2^D

theorem eight_tick_is_2_cubed : eight_tick = 2^3 := rfl

theorem power_of_2_forces_D3 (D : Dimension) (h : 2^D = 8) : D = 3 := by
  match D with
  | 0 => simp at h
  | 1 => simp at h
  | 2 => simp at h
  | 3 => rfl
  | n + 4 =>
    exfalso
    have h1 : 1 ≤ 2^n := Nat.one_le_two_pow
    have h2 : 2^(n+4) = 2^n * 16 := by rw [Nat.pow_add]
    omega

theorem eight_tick_forces_D3 (D : Dimension) :
    EightTickFromDimension D = eight_tick → D = 3 := by
  intro h
  unfold EightTickFromDimension eight_tick at h
  exact power_of_2_forces_D3 D h

def spinorDimension (D : Dimension) : ℕ := 2^(D / 2)

theorem spinor_dim_D3 : spinorDimension 3 = 2 := rfl

theorem spinor_dim_D1 : spinorDimension 1 = 1 := rfl

theorem spinor_dim_D2 : spinorDimension 2 = 2 := rfl

theorem spinor_dim_D4 : spinorDimension 4 = 4 := rfl

def SupportsNontrivialLinking (D : Dimension) : Prop :=
  RecognitionPhysics.Forcing.ThreeDimensions.DetectsNontrivialLinking D

theorem D3_has_linking : SupportsNontrivialLinking 3 :=
  (RecognitionPhysics.Forcing.ThreeDimensions.linking_iff_three 3).mpr rfl

theorem linking_requires_D3 (D : Dimension) :
    SupportsNontrivialLinking D → D = 3 :=
  (RecognitionPhysics.Forcing.ThreeDimensions.linking_iff_three D).mp

theorem D1_no_linking : ¬SupportsNontrivialLinking 1 :=
  fun h => absurd (linking_requires_D3 1 h) (by norm_num)

theorem D2_no_linking : ¬SupportsNontrivialLinking 2 :=
  fun h => absurd (linking_requires_D3 2 h) (by norm_num)

theorem D4_no_linking : ¬SupportsNontrivialLinking 4 :=
  fun h => absurd (linking_requires_D3 4 h) (by norm_num)

theorem high_D_no_linking (D : Dimension) (hD : D ≥ 4) :
    ¬SupportsNontrivialLinking D := by
  intro h
  have heq := linking_requires_D3 D h
  subst heq
  norm_num at hD

instance : DecidablePred SupportsNontrivialLinking := fun D =>
  if h : D = 3 then isTrue (by rw [h]; exact D3_has_linking)
  else isFalse (fun hlink => h (linking_requires_D3 D hlink))

theorem gap_45_factorization : gap_45 = 9 * 5 := rfl

theorem gap_45_has_factor_9 : 9 ∣ gap_45 := ⟨5, rfl⟩

theorem sync_factorization : sync_period = 8 * 45 := by
  unfold sync_period eight_tick gap_45

  rfl

theorem sync_prime_factorization : sync_period = 2^3 * 3^2 * 5 := by
  unfold sync_period eight_tick gap_45; rfl

theorem rotation_period : sync_period = 360 := sync_period_eq_360

theorem eight_divides_sync_period : 2^3 ∣ sync_period := by
  rw [sync_period_eq_360]
  use 45; rfl

end DimensionForcing
end Foundation
end RecognitionPhysics.Derivation
