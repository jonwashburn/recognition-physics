import Mathlib
import RecognitionPhysics.Derivation.Constants

namespace RecognitionPhysics.Derivation
namespace Constants
namespace PhiLadder

open Real

theorem phi_eq_goldenRatio : phi = Real.goldenRatio := rfl

theorem phi_pos : 0 < phi := by
  rw [phi_eq_goldenRatio]; exact Real.goldenRatio_pos

theorem phi_ne_zero : phi ≠ 0 := ne_of_gt phi_pos

theorem one_lt_phi : 1 < phi := by
  rw [phi_eq_goldenRatio]; exact Real.one_lt_goldenRatio

theorem phi_irrational : Irrational phi := by
  rw [phi_eq_goldenRatio]; exact Real.goldenRatio_irrational

theorem phi_zpow_eq_fib (n : ℤ) :
    phi ^ n = (Int.fib n : ℝ) * phi + (Int.fib (n - 1) : ℝ) := by
  have hφ : Real.goldenRatio ≠ 0 := Real.goldenRatio_ne_zero
  have hψ : Real.goldenConj ≠ 0 := Real.goldenConj_ne_zero
  have h5 : Real.sqrt 5 ≠ 0 := by positivity
  have hsub : Real.goldenRatio - Real.goldenConj = Real.sqrt 5 :=
    Real.goldenRatio_sub_goldenConj
  rw [phi_eq_goldenRatio, Real.coe_intFib_eq, Real.coe_intFib_eq,
      zpow_sub₀ hφ, zpow_sub₀ hψ, zpow_one, zpow_one]

  have e1 : Real.goldenRatio ^ n / Real.goldenRatio
      = -(Real.goldenRatio ^ n * Real.goldenConj) := by
    rw [div_eq_mul_inv, Real.inv_goldenRatio]; ring
  have e2 : Real.goldenConj ^ n / Real.goldenConj
      = -(Real.goldenConj ^ n * Real.goldenRatio) := by
    rw [div_eq_mul_inv, Real.inv_goldenConj]; ring
  rw [e1, e2, div_mul_eq_mul_div, ← add_div, eq_div_iff h5, ← hsub]
  ring

theorem phi_pow_succ_eq_fib (n : ℕ) :
    phi ^ (n + 1) = (Nat.fib (n + 1) : ℝ) * phi + (Nat.fib n : ℝ) := by
  rw [phi_eq_goldenRatio, ← Real.goldenRatio_mul_fib_succ_add_fib n]
  ring

theorem int_combination_unique {a b c d : ℤ}
    (h : (a : ℝ) * phi + (b : ℝ) = (c : ℝ) * phi + (d : ℝ)) : a = c ∧ b = d := by
  have hirr : Irrational phi := phi_irrational
  have hac : a = c := by
    by_contra hne
    have hk : ((a - c : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (sub_ne_zero.mpr hne)
    have hval : phi = ((d - b : ℤ) : ℝ) / ((a - c : ℤ) : ℝ) := by
      rw [eq_div_iff hk]
      push_cast
      linear_combination h
    exact hirr.ne_rational (d - b) (a - c) hval
  refine ⟨hac, ?_⟩
  subst hac
  have : (b : ℝ) = (d : ℝ) := by linarith
  exact_mod_cast this

theorem rung_of_value_unique {m n : ℤ} (h : phi ^ m = phi ^ n) : m = n := by
  have hlog : Real.log (phi ^ m) = Real.log (phi ^ n) := by rw [h]
  rw [Real.log_zpow, Real.log_zpow] at hlog
  have hpos : Real.log phi ≠ 0 := ne_of_gt (Real.log_pos one_lt_phi)
  have hmn : (m : ℝ) = (n : ℝ) := mul_right_cancel₀ hpos hlog
  exact_mod_cast hmn

theorem ladder_injective : Function.Injective (fun n : ℤ => phi ^ n) :=
  fun _ _ h => rung_of_value_unique h

theorem fib_pair_of_value_unique {m n : ℤ} (h : phi ^ m = phi ^ n) :
    Int.fib m = Int.fib n ∧ Int.fib (m - 1) = Int.fib (n - 1) := by
  rw [phi_zpow_eq_fib, phi_zpow_eq_fib] at h
  exact int_combination_unique h

theorem phi_pow_succ_bracket (n : ℕ) {lo hi : ℝ} (hlo : lo ≤ phi) (hhi : phi ≤ hi) :
    (Nat.fib (n + 1) : ℝ) * lo + (Nat.fib n : ℝ) ≤ phi ^ (n + 1) ∧
      phi ^ (n + 1) ≤ (Nat.fib (n + 1) : ℝ) * hi + (Nat.fib n : ℝ) := by
  have hfib : (0 : ℝ) ≤ (Nat.fib (n + 1) : ℝ) := by positivity
  rw [phi_pow_succ_eq_fib n]
  exact ⟨by nlinarith, by nlinarith⟩

theorem sqrt5_lower : (2.23606797749 : ℝ) < Real.sqrt 5 := by
  rw [show (5 : ℝ) = 5 from rfl]
  have h : (2.23606797749 : ℝ) ^ 2 < 5 := by norm_num
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5),
    Real.sqrt_nonneg 5, h]

theorem sqrt5_upper : Real.sqrt 5 < (2.2360679775 : ℝ) := by
  have h : (5 : ℝ) < (2.2360679775 : ℝ) ^ 2 := by norm_num
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5),
    Real.sqrt_nonneg 5, h]

theorem phi_lower : (1.618033988745 : ℝ) < phi := by
  have := sqrt5_lower
  rw [show phi = (1 + Real.sqrt 5) / 2 from rfl]
  linarith

theorem phi_upper : phi < (1.61803398875 : ℝ) := by
  have := sqrt5_upper
  rw [show phi = (1 + Real.sqrt 5) / 2 from rfl]
  linarith

theorem phi_pow_succ_box (n : ℕ) :
    (Nat.fib (n + 1) : ℝ) * 1.618033988745 + (Nat.fib n : ℝ) ≤ phi ^ (n + 1) ∧
      phi ^ (n + 1) ≤ (Nat.fib (n + 1) : ℝ) * 1.61803398875 + (Nat.fib n : ℝ) :=
  phi_pow_succ_bracket n (le_of_lt phi_lower) (le_of_lt phi_upper)

theorem phi_sq : phi ^ 2 = phi + 1 := by
  rw [phi_eq_goldenRatio]; exact Real.goldenRatio_sq

theorem phi_inv_eq_sub_one : phi⁻¹ = phi - 1 := by
  rw [inv_eq_one_div, div_eq_iff phi_ne_zero]
  linear_combination -phi_sq

theorem phi_cubed : phi ^ (3 : ℕ) = phi * (phi + 1) := by
  linear_combination phi * phi_sq

theorem phi_neg_three_mul_succ : phi ^ (-3 : ℤ) * (phi + 1) = phi - 1 := by
  have hne : phi ≠ 0 := phi_ne_zero
  have hp1 : phi + 1 ≠ 0 := ne_of_gt (by linarith [phi_pos])
  have hz : phi ^ (-3 : ℤ) = (phi ^ (3 : ℕ))⁻¹ := by
    rw [show (-3 : ℤ) = -((3 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
  rw [hz, phi_cubed, ← phi_inv_eq_sub_one]
  field_simp

private theorem rung_identifiable_of_lt {x c : ℝ} {m n : ℤ}
    (hc : c ≤ phi ^ (-3 : ℤ)) (hmn : m < n)
    (hm : |x - phi ^ m| < c * phi ^ m)
    (hn : |x - phi ^ n| < c * phi ^ n) : False := by
  have hp : ∀ k : ℤ, (0 : ℝ) < phi ^ k := fun k => zpow_pos phi_pos k
  have hpn1 : (0 : ℝ) < phi ^ (n - 1) := hp (n - 1)
  have hc0 : 0 ≤ c := by
    by_contra hneg
    push_neg at hneg
    have hlt : c * phi ^ m < 0 := mul_neg_of_neg_of_pos hneg (hp m)
    exact absurd (lt_of_le_of_lt (abs_nonneg _) hm) (by linarith)
  have hupper : x < phi ^ m * (1 + c) := by
    have h := (abs_lt.mp hm).2; nlinarith
  have hlower : phi ^ n * (1 - c) < x := by
    have h := (abs_lt.mp hn).1; nlinarith
  have hle : phi ^ m ≤ phi ^ (n - 1) :=
    zpow_le_zpow_right₀ (le_of_lt one_lt_phi) (by omega)
  have hstep : phi ^ n = phi ^ (n - 1) * phi := by
    rw [← zpow_add_one₀ phi_ne_zero]; congr 1; omega

  have hthr : 1 + c ≤ phi * (1 - c) := by
    have hpp : (0 : ℝ) < phi + 1 := by linarith [phi_pos]
    have hmul := mul_le_mul_of_nonneg_right hc (le_of_lt hpp)
    rw [phi_neg_three_mul_succ] at hmul
    nlinarith [hmul]

  have h1 : phi ^ (n - 1) * phi * (1 - c) < phi ^ (n - 1) * (1 + c) :=
    calc phi ^ (n - 1) * phi * (1 - c) = phi ^ n * (1 - c) := by rw [hstep]
      _ < x := hlower
      _ < phi ^ m * (1 + c) := hupper
      _ ≤ phi ^ (n - 1) * (1 + c) :=
          mul_le_mul_of_nonneg_right hle (by linarith)
  have h2 : phi ^ (n - 1) * (1 + c) ≤ phi ^ (n - 1) * (phi * (1 - c)) :=
    mul_le_mul_of_nonneg_left hthr (le_of_lt hpn1)
  nlinarith [h1, h2]

theorem rung_identifiable {x c : ℝ} {m n : ℤ}
    (hc : c ≤ phi ^ (-3 : ℤ))
    (hm : |x - phi ^ m| < c * phi ^ m)
    (hn : |x - phi ^ n| < c * phi ^ n) : m = n := by
  rcases lt_trichotomy m n with h | h | h
  · exact absurd (rung_identifiable_of_lt hc h hm hn) (by simp)
  · exact h
  · exact absurd (rung_identifiable_of_lt hc h hn hm) (by simp)

theorem identifiability_threshold_bounds :
    (0.2360 : ℝ) < phi ^ (-3 : ℤ) ∧ phi ^ (-3 : ℤ) < 0.2361 := by
  have h := phi_zpow_eq_fib (-3)
  have h3 : Int.fib (-3) = 2 := by decide
  have h4 : Int.fib (-3 - 1) = -3 := by decide
  rw [h3, h4] at h
  push_cast at h
  refine ⟨?_, ?_⟩ <;> nlinarith [phi_lower, phi_upper, h]

example : phi ^ 8 = 21 * phi + 13 := by
  have h := phi_pow_succ_eq_fib 7; norm_num at h; linarith

example : phi ^ 10 = 55 * phi + 34 := by
  have h := phi_pow_succ_eq_fib 9; norm_num at h; linarith

example : phi ^ 12 = 144 * phi + 89 := by
  have h := phi_pow_succ_eq_fib 11; norm_num at h; linarith

theorem phi_neg_three : phi ^ (-3 : ℤ) = 2 * phi - 3 := by
  have h := phi_zpow_eq_fib (-3)
  have h3 : Int.fib (-3) = 2 := by decide
  have h4 : Int.fib (-3 - 1) = -3 := by decide
  rw [h3, h4] at h
  push_cast at h
  linarith

theorem phi_neg_two : phi ^ (-2 : ℤ) = 2 - phi := by
  have h := phi_zpow_eq_fib (-2)
  have h2 : Int.fib (-2) = -1 := by decide
  have h3 : Int.fib (-2 - 1) = 2 := by decide
  rw [h2, h3] at h
  push_cast at h
  linarith

example : (303 : ℝ) < phi ^ 12 ∧ phi ^ 12 < 328 := by
  have h := phi_pow_succ_box 11; norm_num at h; constructor <;> linarith [h.1, h.2]

example : (4 : ℝ) < phi ^ 3 ∧ phi ^ 3 < 8 := by
  have h := phi_pow_succ_box 2; norm_num at h; constructor <;> linarith [h.1, h.2]

example : (199.0 : ℝ) < phi ^ 11 ∧ phi ^ 11 < 199.05 := by
  have h := phi_pow_succ_box 10; norm_num at h; constructor <;> linarith [h.1, h.2]

example : (11.09 : ℝ) < phi ^ 5 := by
  have h := phi_pow_succ_box 4; norm_num at h; linarith [h.1]

example : (2.53e9 : ℝ) < phi ^ 45 := by
  have h := phi_pow_succ_box 44; norm_num at h; linarith [h.1]

end PhiLadder
end Constants
end RecognitionPhysics.Derivation
