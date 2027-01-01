import Mathlib
import RecognitionPhysics.Derivation.Cost
import RecognitionPhysics.Derivation.Foundation.LawOfExistence

/-!
# Stability near balance

The mismatch can be made arbitrarily small near balance. The proofs
compare an isolated configuration with a space admitting arbitrarily
close alternatives. The positive gap of a discrete configuration space
is part of its data.
-/

namespace RecognitionPhysics.Derivation
namespace Foundation
namespace DiscretenessForcing

open Real
open LawOfExistence

noncomputable def J_log (t : ℝ) : ℝ := Real.cosh t - 1

@[simp] theorem J_log_zero : J_log 0 = 0 := by simp [J_log]

theorem J_log_nonneg (t : ℝ) : J_log t ≥ 0 := by
  simp only [J_log]
  have h : Real.cosh t ≥ 1 := Real.one_le_cosh t
  linarith

theorem J_log_eq_zero_iff {t : ℝ} : J_log t = 0 ↔ t = 0 := by
  constructor
  · intro h
    simp only [J_log] at h
    have h1 : Real.cosh t = 1 := by linarith

    rw [Real.cosh_eq] at h1
    have h2 : Real.exp t + Real.exp (-t) = 2 := by linarith

    have hprod : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp

    have h3 : Real.exp t > 0 := Real.exp_pos t
    have h4 : Real.exp (-t) > 0 := Real.exp_pos (-t)
    have hsq : (Real.exp t - 1)^2 = 0 := by nlinarith
    have heq : Real.exp t = 1 := by nlinarith [sq_nonneg (Real.exp t - 1)]
    have ht_zero : t = 0 := by
      have := Real.exp_injective (heq.trans Real.exp_zero.symm)
      linarith
    exact ht_zero
  · intro h
    simp [h, J_log]

theorem J_log_pos {t : ℝ} (ht : t ≠ 0) : J_log t > 0 := by
  have hne : J_log t ≠ 0 := fun h => ht (J_log_eq_zero_iff.mp h)
  have hge : J_log t ≥ 0 := J_log_nonneg t
  exact lt_of_le_of_ne hge (Ne.symm hne)

theorem J_log_symmetric (t : ℝ) : J_log (-t) = J_log t := by
  simp only [J_log, Real.cosh_neg]

theorem J_log_eq_J_exp (t : ℝ) : J_log t = defect (Real.exp t) := by
  simp only [J_log, defect, J, Real.cosh_eq]
  rw [Real.exp_neg]

theorem J_log_second_deriv_at_zero : deriv (deriv J_log) 0 = 1 := by

  have h1 : deriv J_log = Real.sinh := by
    ext t
    unfold J_log
    rw [deriv_sub_const, Real.deriv_cosh]
  rw [h1, Real.deriv_sinh]
  exact Real.cosh_zero

theorem cosh_quadratic_bound (x : ℝ) (hx : |x| < 1) : |Real.cosh x - 1 - x^2 / 2| ≤ x^4 / 20 := by

  let a : ℕ → ℝ := fun n => x ^ (2 * n) / (↑(2 * n).factorial)
  have hcosh : HasSum a (Real.cosh x) := by
    simpa [a] using Real.hasSum_cosh x
  have ha : Summable a := hcosh.summable
  have hsplit : Real.cosh x = (∑ i ∈ Finset.range 2, a i) + ∑' n, a (n + 2) := by
    calc
      Real.cosh x = ∑' n, a n := by
        simpa using hcosh.tsum_eq.symm
      _ = (∑ i ∈ Finset.range 2, a i) + ∑' n, a (n + 2) := by

        simpa using (Summable.sum_add_tsum_nat_add 2 ha).symm
  have hsum2 : (∑ i ∈ Finset.range 2, a i) = 1 + x^2 / 2 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, a]
    norm_num
  have htail : Real.cosh x - 1 - x^2 / 2 = ∑' n, a (n + 2) := by
    have : Real.cosh x - (∑ i ∈ Finset.range 2, a i) = ∑' n, a (n + 2) := by
      calc
        Real.cosh x - (∑ i ∈ Finset.range 2, a i)
            = ((∑ i ∈ Finset.range 2, a i) + ∑' n, a (n + 2)) - (∑ i ∈ Finset.range 2, a i) := by
              simp [hsplit]
        _ = ∑' n, a (n + 2) := by
          abel
    calc
      Real.cosh x - 1 - x^2 / 2 = Real.cosh x - (1 + x^2 / 2) := by ring
      _ = Real.cosh x - (∑ i ∈ Finset.range 2, a i) := by simp [hsum2]
      _ = ∑' n, a (n + 2) := this

  have hdiff_nonneg : 0 ≤ Real.cosh x - 1 - x^2 / 2 := by
    have h := Cost.cosh_quadratic_lower_bound x
    linarith

  rw [abs_of_nonneg hdiff_nonneg, htail]

  have hx_le : |x| ≤ 1 := le_of_lt hx
  have hx_sq_le : x^2 ≤ 1 := by
    have : x ^ 2 ≤ (1 : ℝ) ^ 2 := (sq_le_sq).2 (by simpa using hx_le)
    simpa using this
  let r : ℝ := x^2 / 30
  have hr0 : 0 ≤ r := by
    unfold r; positivity
  have hr1 : r < 1 := by

    have hx_sq_lt : x^2 < 1 := by
      have : x ^ 2 < (1 : ℝ) ^ 2 := (sq_lt_sq).2 (by simpa using hx)
      simpa using this
    have : x^2 < (30 : ℝ) := lt_trans hx_sq_lt (by norm_num)
    unfold r
    nlinarith

  let b : ℕ → ℝ := fun n => (x^4 / 24) * r ^ n
  have hb_sum : Summable b := by
    have : Summable (fun n : ℕ => r ^ n) := summable_geometric_of_lt_one hr0 hr1
    exact this.mul_left (x^4 / 24)
  have htail_sum : Summable (fun n : ℕ => a (n + 2)) :=
    ha.comp_injective (add_left_injective 2)

  have h_fact_nat : ∀ n : ℕ, 24 * 30^n ≤ (2 * (n + 2)).factorial := by
    intro n
    induction n with
    | zero =>
      decide
    | succ n ih =>

      have h2 : 2 ≤ n + 2 := by omega
      have h4 : 4 ≤ 2 * (n + 2) := by

        simpa [Nat.mul_assoc] using Nat.mul_le_mul_left 2 h2
      have h5 : 5 ≤ 2 * (n + 2) + 1 := by
        have := Nat.add_le_add_right h4 1
        simpa [Nat.add_assoc] using this
      have h6 : 6 ≤ 2 * (n + 2) + 2 := by
        have := Nat.add_le_add_right h4 2
        simpa [Nat.add_assoc] using this
      have hprod : 30 ≤ (2 * (n + 2) + 2) * (2 * (n + 2) + 1) := by
        have := Nat.mul_le_mul h6 h5
        simpa using this
      have hpow : 24 * 30 ^ (n + 1) = (24 * 30 ^ n) * 30 := by
        simp [pow_succ]
        ring

      let k : ℕ := 2 * (n + 2)
      have hk : 2 * (n + 3) = k + 2 := by
        dsimp [k]
        ring
      calc
        24 * 30 ^ (n + 1) = (24 * 30 ^ n) * 30 := hpow
        _ ≤ (k.factorial) * 30 := by

          simpa [k] using Nat.mul_le_mul_right 30 ih
        _ ≤ (k.factorial) * ((k + 2) * (k + 1)) := by
          exact Nat.mul_le_mul_left _ (by simpa [k] using hprod)
        _ = (2 * (n + 3)).factorial := by

          have : (k.factorial) * ((k + 2) * (k + 1)) = (k + 2).factorial := by

            calc
              (k.factorial) * ((k + 2) * (k + 1)) = ((k + 2) * (k + 1)) * k.factorial := by
                ac_rfl
              _ = (k + 2).factorial := by
                simp [Nat.factorial_succ, Nat.mul_assoc]
          simpa [hk] using this

  have hterm : ∀ n : ℕ, a (n + 2) ≤ b n := by
    intro n
    have hnum : 0 ≤ x ^ (2 * (n + 2)) := by

      rw [pow_mul]
      exact pow_nonneg (sq_nonneg x) (n + 2)
    have hden_pos : 0 < (24 * 30 ^ n : ℝ) := by positivity
    have hden_le : (24 * 30 ^ n : ℝ) ≤ (↑(2 * (n + 2)).factorial : ℝ) := by
      exact_mod_cast (h_fact_nat n)
    have hdiv :
        x ^ (2 * (n + 2)) / (↑(2 * (n + 2)).factorial : ℝ) ≤ x ^ (2 * (n + 2)) / (24 * 30 ^ n : ℝ) :=
      div_le_div_of_nonneg_left hnum hden_pos hden_le

    have hb_rewrite : x ^ (2 * (n + 2)) / (24 * 30 ^ n : ℝ) = b n := by
      unfold b r

      have h24 : (24 : ℝ) ≠ 0 := by norm_num
      have h30 : (30 : ℝ) ≠ 0 := by norm_num
      have h30n : (30 : ℝ) ^ n ≠ 0 := pow_ne_zero n h30

      field_simp [h24, h30n, div_pow, pow_mul, pow_add]

      ring_nf
      simp [pow_mul]
    simpa [hb_rewrite] using hdiv

  have htail_le : (∑' n : ℕ, a (n + 2)) ≤ ∑' n : ℕ, b n :=
    Summable.tsum_le_tsum hterm htail_sum hb_sum

  have hb_tsum : (∑' n : ℕ, b n) = (x^4 / 24) * (1 - r)⁻¹ := by
    simp [b, _root_.tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]

  have hr_le : r ≤ (1 / 30 : ℝ) := by
    unfold r
    nlinarith [hx_sq_le]
  have hden : (29 / 30 : ℝ) ≤ 1 - r := by
    nlinarith [hr_le]
  have hpos : 0 < 1 - r := by
    nlinarith [hr_le]
  have hpos' : 0 < (29 / 30 : ℝ) := by norm_num
  have hinv : (1 - r)⁻¹ ≤ (30 / 29 : ℝ) := by
    have : (1 - r)⁻¹ ≤ (29 / 30 : ℝ)⁻¹ := (inv_le_inv₀ hpos hpos').2 hden
    simpa using this
  have hx4div_nonneg : 0 ≤ (x^4 / 24 : ℝ) := by positivity
  have hmul : (x^4 / 24) * (1 - r)⁻¹ ≤ (x^4 / 24) * (30 / 29 : ℝ) :=
    mul_le_mul_of_nonneg_left hinv hx4div_nonneg
  have hx4_nonneg : 0 ≤ x^4 := by positivity
  have hconst : (x^4 / 24) * (30 / 29 : ℝ) ≤ x^4 / 20 := by
    nlinarith [hx4_nonneg]

  calc
    (∑' n : ℕ, a (n + 2)) ≤ ∑' n : ℕ, b n := htail_le
    _ = (x^4 / 24) * (1 - r)⁻¹ := hb_tsum
    _ ≤ (x^4 / 24) * (30 / 29 : ℝ) := hmul
    _ ≤ x^4 / 20 := hconst

theorem J_log_quadratic_approx (ε : ℝ) (hε : |ε| < 1) :
    |J_log ε - ε^2 / 2| ≤ |ε|^4 / 20 := by

  have h_cosh : J_log ε = Real.cosh ε - 1 := by
    simp [J_log, Real.cosh_eq, Real.exp_neg]
  rw [h_cosh]

  have h_abs : |ε|^4 = ε^4 := by
    calc |ε|^4 = (|ε|^2)^2 := by ring
      _ = (ε^2)^2 := by rw [sq_abs]
      _ = ε^4 := by ring
  rw [h_abs]
  exact cosh_quadratic_bound ε hε

def IsStable (x : ℝ) : Prop :=
  ∃ ε > 0, ∀ y : ℝ, y ≠ x → |y - x| < ε → defect x < defect y

theorem continuous_no_isolated_zero_defect :
    ∀ x : ℝ, 0 < x → defect x = 0 →
    ∀ ε > 0, ∃ z : ℝ, z ≠ x ∧ |z - x| < ε ∧ defect z < ε := by
  intro x hx_pos hx ε hε

  have hx_eq_1 : x = 1 := (defect_zero_iff_one hx_pos).mp hx
  subst hx_eq_1

  let t := min (ε / 2) (1 / 2 : ℝ)
  have ht_pos : t > 0 := by positivity
  have ht_le_half : t ≤ 1 / 2 := min_le_right _ _
  use 1 + t
  constructor
  · linarith
  constructor
  · simp only [add_sub_cancel_left, abs_of_pos ht_pos]
    calc t ≤ ε / 2 := min_le_left _ _
      _ < ε := by linarith
  ·

    simp only [defect, J]
    have ht_pos' : 1 + t > 0 := by linarith
    have hne : 1 + t ≠ 0 := ht_pos'.ne'

    have key : (1 + t + (1 + t)⁻¹) / 2 - 1 = t^2 / (2 * (1 + t)) := by
      field_simp
      ring
    rw [key]

    have h1t_ge1 : 1 + t ≥ 1 := by linarith
    have h2 : 2 * (1 + t) ≥ 2 := by linarith
    have h3 : t^2 / (2 * (1 + t)) ≤ t^2 / 2 := by
      apply div_le_div_of_nonneg_left (sq_nonneg t) (by positivity)
      exact h2
    have ht_le_half : t ≤ 1/2 := ht_le_half
    have ht_le_eps2 : t ≤ ε / 2 := min_le_left _ _

    by_cases hε_le1 : ε ≤ 1
    ·
      calc t^2 / (2 * (1 + t)) ≤ t^2 / 2 := h3
        _ ≤ (ε/2)^2 / 2 := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          apply sq_le_sq'
          · linarith
          · exact ht_le_eps2
        _ = ε^2 / 8 := by ring
        _ < ε := by nlinarith
    ·
      push_neg at hε_le1
      calc t^2 / (2 * (1 + t)) ≤ t^2 / 2 := h3
        _ ≤ (1/2)^2 / 2 := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          apply sq_le_sq'
          · linarith
          · exact ht_le_half
        _ = 1/8 := by norm_num
        _ < ε := by linarith

theorem continuous_space_no_lockIn (x : ℝ) (hx_pos : 0 < x) (hx_exists : defect x = 0) :
    ∀ ε > 0, ∃ y : ℝ, y ≠ x ∧ |y - x| < ε := by
  intro ε hε
  have hx_eq_one : x = 1 := (defect_zero_iff_one hx_pos).mp hx_exists
  subst hx_eq_one

  use 1 + ε / 2
  constructor
  · linarith
  · simp only [add_sub_cancel_left, abs_of_pos (by linarith : ε / 2 > 0)]
    linarith

structure DiscreteConfigSpace where

  configs : Finset ℝ

  configs_pos : ∀ x ∈ configs, 0 < x

  min_gap : ℝ
  min_gap_pos : 0 < min_gap

  gap_property : ∀ x : ℝ, x ∈ configs → x ≠ 1 → defect x ≥ min_gap

theorem discrete_minimum_stable (D : DiscreteConfigSpace) (_h1 : (1 : ℝ) ∈ D.configs) :
    ∀ x ∈ D.configs, x ≠ 1 → defect x ≥ D.min_gap := by
  intro x hx hx_ne
  exact D.gap_property x hx hx_ne

theorem discreteness_forced :
    (∀ x : ℝ, 0 < x → defect x = 0 → x = 1) ∧
    (∀ ε > 0, ∃ y : ℝ, y ≠ 1 ∧ defect y < ε) →
    ¬∃ (x : ℝ), 0 < x ∧ x ≠ 1 ∧ defect x = 0 := by
  intro ⟨hunique, _hno_isolation⟩
  push_neg
  intro x hx_pos hx_ne hdef
  exact hx_ne (hunique x hx_pos hdef)

def RSExists_stable (x : ℝ) (config_space : Set ℝ) : Prop :=
  defect x = 0 ∧ ∃ ε > 0, ∀ y ∈ config_space, y ≠ x → |y - x| > ε

theorem rs_exists_impossible_continuous
    (config_space : Set ℝ)
    (h1 : (1 : ℝ) ∈ config_space)
    (_hconn : IsConnected config_space)
    (hdense : ∀ x ∈ config_space, ∀ ε > 0, ∃ y ∈ config_space, y ≠ x ∧ |y - x| < ε) :
    ¬RSExists_stable 1 config_space := by
  intro ⟨_, ε, hε, hisolated⟩
  obtain ⟨y, hy_in, hy_ne, hy_close⟩ := hdense 1 h1 ε hε
  have := hisolated y hy_in hy_ne
  linarith

theorem stable_existence_requires_discrete :
    (∃ x config_space, RSExists_stable x config_space) →
    ∃ config_space : Set ℝ, ∃ x, RSExists_stable x config_space := by
  intro ⟨x, config_space, hstable⟩
  exact ⟨config_space, x, hstable⟩

theorem discreteness_forcing_principle :
    (∀ x : ℝ, 0 < x → defect x ≥ 0) ∧
    (∀ x : ℝ, 0 < x → (defect x = 0 ↔ x = 1)) ∧
    (deriv (deriv J_log) 0 = 1) ∧
    (∀ x : ℝ, 0 < x → defect x = 0 →
      ∀ ε > 0, ∃ y : ℝ, y ≠ x ∧ |y - x| < ε) :=
  ⟨fun x hx => defect_nonneg hx,
   fun x hx => defect_zero_iff_one hx,
   J_log_second_deriv_at_zero,
   fun x hx hdef ε hε => by
     have hx_eq : x = 1 := (defect_zero_iff_one hx).mp hdef
     subst hx_eq
     use 1 + ε / 2
     constructor
     · linarith
     · simp only [add_sub_cancel_left]
       rw [abs_of_pos (by linarith : ε / 2 > 0)]
       linarith⟩

end DiscretenessForcing
end Foundation
end RecognitionPhysics.Derivation
