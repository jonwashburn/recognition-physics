import Mathlib

namespace RecognitionPhysics.Masses.FluxRecoil
noncomputable section
open scoped BigOperators

def product (a : ℕ → ℝ) (n : ℕ) : ℝ := ∏ i ∈ Finset.range n, a i

theorem product_succ (a : ℕ → ℝ) (n : ℕ) :
    product a (n+1) = product a n * a n := by
  exact Finset.prod_range_succ a n

theorem history_balance (w a b : ℕ → ℝ) (n : ℕ)
    (hw : ∀ i, w i ≠ 0)
    (hb : ∀ i < n, w i * a i = w (i+1) * b i) :
    w 0 * product a n = w n * product b n := by
  induction n with
  | zero => simp only [product, Finset.range_zero, Finset.prod_empty, mul_one]
  | succ n ih =>
    have hn := ih (fun i hi => hb i (Nat.lt_trans hi (Nat.lt_succ_self n)))
    apply mul_left_cancel₀ (hw n)
    calc
      w n * (w 0 * product a (n+1)) =
          (w 0 * product a n) * (w n * a n) := by rw [product_succ]; ring
      _ = (w n * product b n) * (w (n+1) * b n) := by rw [hn, hb n (Nat.lt_succ_self n)]
      _ = w n * (w (n+1) * product b (n+1)) := by rw [product_succ]; ring

theorem history_ratio (w a b : ℕ → ℝ) (n : ℕ)
    (hw : ∀ i, w i ≠ 0) (hbr : product b n ≠ 0)
    (hb : ∀ i < n, w i * a i = w (i+1) * b i) :
    product a n / product b n = w n / w 0 := by
  have h := history_balance w a b n hw hb
  apply (div_eq_div_iff hbr (hw 0)).mpr
  nlinarith only [h]

theorem closed_history_products (w a b : ℕ → ℝ) (n : ℕ)
    (hw : ∀ i, w i ≠ 0) (hclosed : w n = w 0)
    (hb : ∀ i < n, w i * a i = w (i+1) * b i) :
    product a n = product b n := by
  have h := history_balance w a b n hw hb
  rw [hclosed] at h
  exact mul_left_cancel₀ (hw 0) h

theorem blind_loop_forces_equal_density (u v forward backward : ℝ)
    (hbalance : u * forward = v * backward)
    (hblind : forward = backward) (hpositive : backward ≠ 0) : u = v := by
  rw [hblind] at hbalance
  exact mul_right_cancel₀ hpositive hbalance

theorem summable_translation_density_zero (f : ℤ → ℝ) (d : ℤ)
    (hd : d ≠ 0) (hf : Summable f) (hn : ∀ n, 0 ≤ f n)
    (hperiod : ∀ n, f (n+d) = f n) : ∀ n, f n = 0 := by
  intro n
  have he (k : ℕ) : f (n + (k : ℤ)*d) = f n := by
    induction k with
    | zero => simp only [Nat.cast_zero, zero_mul, add_zero]
    | succ k ih =>
      rw [Nat.cast_add, Nat.cast_one]
      have harg : n + ((k : ℤ)+1)*d = (n+(k : ℤ)*d)+d := by ring
      rw [harg, hperiod, ih]
  have hi : Function.Injective (fun k : ℕ => n+(k : ℤ)*d) := by
    intro a b hab
    have hz : (a : ℤ) = (b : ℤ) := mul_right_cancel₀ hd (add_left_cancel hab)
    exact_mod_cast hz
  have hs := hf.comp_injective hi
  simp only [Function.comp_def, he] at hs
  by_contra hzero
  have hp : 0 < f n := lt_of_le_of_ne (hn n) (Ne.symm hzero)
  haveI : Finite ℕ := Finite.of_summable_const hp hs
  exact not_finite ℕ

theorem no_summable_blind_loop_density (f : ℤ → ℝ) (d : ℤ)
    (hd : d ≠ 0) (hf : Summable f) (hn : ∀ n, 0 ≤ f n)
    (a b : ℤ → ℝ) (hb : ∀ n, b n ≠ 0)
    (hblind : ∀ n, a n = b n)
    (hbalance : ∀ n, f n * a n = f (n+d) * b n) : ∀ n, f n = 0 := by
  apply summable_translation_density_zero f d hd hf hn
  intro n
  exact (blind_loop_forces_equal_density _ _ _ _ (hbalance n) (hblind n) (hb n)).symm

def boltzmann (energy : ℤ → ℝ) (n : ℤ) : ℝ := Real.exp (-energy n)

theorem boltzmann_ratio (energy : ℤ → ℝ) (n d : ℤ) :
    boltzmann energy (n+d) / boltzmann energy n =
      Real.exp (energy n - energy (n+d)) := by
  rw [boltzmann, boltzmann, ← Real.exp_sub]
  congr 1
  ring

theorem gaussian_unit_ratio (k : ℝ) (n : ℤ) :
    boltzmann (fun z => k*(z : ℝ)^2) (n+1) /
      boltzmann (fun z => k*(z : ℝ)^2) n = Real.exp (-k*(2*(n : ℝ)+1)) := by
  rw [boltzmann_ratio]
  congr 1
  push_cast
  ring

theorem common_factor_preserves_ratio (a b c : ℝ) (hc : c ≠ 0) :
    (c*a)/(c*b) = a/b := by exact mul_div_mul_left a b hc

theorem gaussian_recoil_not_constant (k : ℝ) (hk : k ≠ 0) :
    Real.exp (-k*(2*(-1 : ℝ)+1)) ≠ Real.exp (-k*(2*(0 : ℝ)+1)) := by
  intro h
  have he := Real.exp_injective h
  apply hk
  linarith

def boundedTest (x : ℝ) : ℝ := x/(1+x)

theorem boundedTest_bounds (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ boundedTest x ∧ boundedTest x ≤ x := by
  have hp : 0 < 1+x := by linarith
  constructor
  · exact div_nonneg hx hp.le
  · rw [boundedTest, div_le_iff₀ hp]
    nlinarith

theorem boundedTest_tangent_gap (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    boundedTest x + (y-x)/(1+x)^2 - boundedTest y =
      (y-x)^2/((1+y)*(1+x)^2) := by
  have hxn : 1+x ≠ 0 := ne_of_gt (by linarith)
  have hyn : 1+y ≠ 0 := ne_of_gt (by linarith)
  unfold boundedTest
  field_simp
  ring

theorem harmonic_row_gap {M : Type*} [Fintype M]
    (p y : M → ℝ) (x : ℝ) (hx : 0 ≤ x) (hy : ∀ m, 0 ≤ y m)
    (hrow : ∑ m, p m = 1) (hharm : ∑ m, p m * y m = x) :
    boundedTest x - (∑ m, p m * boundedTest (y m)) =
      ∑ m, p m * ((y m-x)^2/((1+y m)*(1+x)^2)) := by
  have ht (m : M) := boundedTest_tangent_gap x (y m) hx (hy m)
  have hz : (∑ m, p m*(y m-x)/(1+x)^2) = 0 := by
    rw [← Finset.sum_div]
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hharm, hrow, one_mul,
      sub_self, zero_div]
  calc
    _ = ∑ m, (p m*boundedTest x + p m*(y m-x)/(1+x)^2 -
          p m*boundedTest (y m)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hrow,
        one_mul, hz, add_zero]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro m _
      rw [← ht]
      ring

theorem coboundary_balance (a b p q : ℝ) (hab : a*p = b*q)
    (nu : ℤ → ℝ) (n fs ft : ℤ) :
    (a * nu (n-fs)) * p = (b * nu ((n+(ft-fs))-ft)) * q := by
  have hi : (n+(ft-fs))-ft = n-fs := by ring
  rw [hi]
  nlinarith only [congrArg (fun z : ℝ => z*nu (n-fs)) hab]

end
end RecognitionPhysics.Masses.FluxRecoil
