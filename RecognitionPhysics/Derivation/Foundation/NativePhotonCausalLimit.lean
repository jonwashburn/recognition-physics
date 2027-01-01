import RecognitionPhysics.Derivation.Foundation.NativePhotonDispersion
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.MeanValue

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonCausalLimit

open NativePhotonDispersion
open scoped BigOperators

noncomputable section

def radius (k : Momentum) : ℝ := Real.sqrt (∑ j, (k j) ^ 2)

theorem radius_nonneg (k : Momentum) : 0 ≤ radius k := Real.sqrt_nonneg _

theorem radius_sq (k : Momentum) : radius k ^ 2 = ∑ j, (k j) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem cosine_quadratic_error (t : ℝ) :
    |(1 - Real.cos t) - t ^ 2 / 2| ≤ t ^ 4 / 24 := by
  have hpos : ∀ x : ℝ, 0 < x → |Real.cos x - (1 - x ^ 2 / 2)| ≤ x ^ 4 / 24 := by
    intro x hx
    obtain ⟨y, hy, he⟩ :=
      taylor_mean_remainder_lagrange_iteratedDeriv
        (f := Real.cos) (n := 3) hx Real.contDiff_cos.contDiffOn
    have hp : taylorWithinEval Real.cos 3 (Set.Icc 0 x) 0 x = 1 - x ^ 2 / 2 := by
      norm_num [taylorWithinEval_succ,
        Real.iteratedDerivWithin_cos_Icc _ hx (Set.left_mem_Icc.mpr hx.le),
        show (3 : ℕ) = 2 + 1 from rfl, show (2 : ℕ) = 1 + 1 from rfl]
      <;> ring
    rw [hp] at he
    norm_num [show (4 : ℕ) = 2 * 2 from rfl, Real.iteratedDeriv_even_cos] at he
    rw [he, abs_div, abs_mul, abs_pow, abs_of_nonneg hx.le]
    norm_num
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_left (by positivity : 0 ≤ x ^ 4)
        (Real.abs_cos_le_one y)) (by norm_num)
  have ha : |Real.cos t - (1 - t ^ 2 / 2)| ≤ t ^ 4 / 24 := by
    rcases lt_trichotomy t 0 with ht | ht | ht
    · have h4 : (-t) ^ 4 = t ^ 4 := by ring
      simpa only [Real.cos_neg, neg_sq, h4] using hpos (-t) (neg_pos.mpr ht)
    · subst t; norm_num
    · exact hpos t ht
  have he : (1 - Real.cos t) - t ^ 2 / 2 = -(Real.cos t - (1 - t ^ 2 / 2)) := by ring
  rwa [he, abs_neg]

theorem latticeSymbol_le_radius_sq (k : Momentum) : latticeSymbol k ≤ radius k ^ 2 := by
  rw [radius_sq, latticeSymbol, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => by
    linarith [Real.one_sub_sq_div_two_le_cos (x := k j)]

theorem spatial_squared_error (k : Momentum) :
    radius k ^ 2 - latticeSymbol k ≤ (∑ j, (k j) ^ 4) / 12 := by
  rw [radius_sq, latticeSymbol, Finset.mul_sum, ← Finset.sum_sub_distrib,
    Finset.sum_div]
  apply Finset.sum_le_sum
  intro j _
  have h := (abs_le.mp (cosine_quadratic_error (k j))).1
  linarith

theorem fourth_sum_le_radius_fourth (k : Momentum) :
    (∑ j, (k j) ^ 4) ≤ radius k ^ 4 := by
  have he : radius k ^ 4 = (radius k ^ 2) ^ 2 := by ring
  rw [he, radius_sq]
  simp only [Fin.sum_univ_three]
  nlinarith [sq_nonneg (k 0 * k 1), sq_nonneg (k 0 * k 2), sq_nonneg (k 1 * k 2)]

theorem sqrt_symbol_le_radius (k : Momentum) : Real.sqrt (latticeSymbol k) ≤ radius k := by
  calc
    Real.sqrt (latticeSymbol k) ≤ Real.sqrt (radius k ^ 2) :=
      Real.sqrt_le_sqrt (latticeSymbol_le_radius_sq k)
    _ = radius k := Real.sqrt_sq (radius_nonneg k)

theorem spatial_radial_error (k : Momentum) :
    radius k - Real.sqrt (latticeSymbol k) ≤ radius k ^ 3 / 12 := by
  have hq := radius_nonneg k
  have hr := Real.sqrt_nonneg (latticeSymbol k)
  have hrs := Real.sq_sqrt (latticeSymbol_nonneg k)
  have hrq := sqrt_symbol_le_radius k
  have he : radius k ^ 2 - latticeSymbol k ≤ radius k ^ 4 / 12 :=
    (spatial_squared_error k).trans (div_le_div_of_nonneg_right
      (fourth_sum_le_radius_fourth k) (by norm_num))
  by_cases hzero : radius k = 0
  · rw [hzero]
    nlinarith
  have hqp : 0 < radius k := lt_of_le_of_ne hq (Ne.symm hzero)
  have hprod : (radius k - Real.sqrt (latticeSymbol k)) * radius k ≤
      (radius k ^ 3 / 12) * radius k := by
    have hcross := mul_nonneg hr (sub_nonneg.mpr hrq)
    nlinarith
  exact (mul_le_mul_iff_left₀ hqp).mp (by simpa only [mul_comm] using hprod)

theorem arsinh_le_self {x : ℝ} (hx : 0 ≤ x) : Real.arsinh x ≤ x := by
  have h := Real.self_le_sinh_iff.mpr (Real.arsinh_nonneg_iff.mpr hx)
  simpa only [Real.sinh_arsinh] using h

theorem self_sub_arsinh_le_cube {x : ℝ} (hx : 0 ≤ x) :
    x - Real.arsinh x ≤ x ^ 3 / 6 := by
  have hderiv : ∀ y : ℝ, 0 ≤ (Real.sqrt (1 + y ^ 2))⁻¹ - 1 + y ^ 2 / 2 := by
    intro y
    have hp : 0 < Real.sqrt (1 + y ^ 2) := Real.sqrt_pos.2 (by positivity)
    have hs : (Real.sqrt (1 + y ^ 2)) ^ 2 = 1 + y ^ 2 := Real.sq_sqrt (by positivity)
    have hge : 1 ≤ Real.sqrt (1 + y ^ 2) := by nlinarith [Real.sqrt_nonneg (1 + y ^ 2)]
    have hupper : Real.sqrt (1 + y ^ 2) ≤ 1 + y ^ 2 / 2 := by
      nlinarith [sq_nonneg (Real.sqrt (1 + y ^ 2) - 1)]
    have hmul := mul_le_mul_of_nonneg_left hge (sq_nonneg y)
    have hdiv : 1 - y ^ 2 / 2 ≤ 1 / Real.sqrt (1 + y ^ 2) := by
      apply (le_div_iff₀ hp).2
      nlinarith
    rw [one_div] at hdiv
    linarith
  have hm : Monotone (fun y : ℝ => Real.arsinh y - y + y ^ 3 / 6) := by
    apply monotone_of_hasDerivAt_nonneg
      (f' := fun y => (Real.sqrt (1 + y ^ 2))⁻¹ - 1 + y ^ 2 / 2)
    · intro y
      convert ((Real.hasDerivAt_arsinh y).sub (hasDerivAt_id y)).add
        (((hasDerivAt_id y).pow 3).div_const 6) using 1 <;> norm_num <;> ring
    · exact hderiv
  have h := hm hx
  norm_num at h
  linarith

theorem frequency_error {CE : ℝ} (hCE : 0 ≤ CE) (k : Momentum) :
    0 ≤ CE * radius k - frequency CE k ∧
    CE * radius k - frequency CE k ≤ CE * radius k ^ 3 / 8 := by
  have hr := Real.sqrt_nonneg (latticeSymbol k)
  have hrq := sqrt_symbol_le_radius k
  have ha := arsinh_le_self (div_nonneg hr (by norm_num : (0 : ℝ) ≤ 2))
  have ht := self_sub_arsinh_le_cube (div_nonneg hr (by norm_num : (0 : ℝ) ≤ 2))
  have hs := spatial_radial_error k
  have hc : Real.sqrt (latticeSymbol k) ^ 3 ≤ radius k ^ 3 := pow_le_pow_left₀ hr hrq 3
  have hlo : 0 ≤ radius k - 2 * Real.arsinh (Real.sqrt (latticeSymbol k) / 2) := by linarith
  have hup : radius k - 2 * Real.arsinh (Real.sqrt (latticeSymbol k) / 2) ≤ radius k ^ 3 / 8 := by
    nlinarith
  unfold frequency
  constructor
  · nlinarith [mul_nonneg hCE hlo]
  · nlinarith [mul_le_mul_of_nonneg_left hup hCE]

theorem exact_native_shell {CE : ℝ} (hCE : CE ≠ 0) (k : Momentum) :
    4 * Real.sinh (frequency CE k / (2 * CE)) ^ 2 = latticeSymbol k := by
  have he : frequency CE k / (2 * CE) = Real.arsinh (Real.sqrt (latticeSymbol k) / 2) := by
    unfold frequency
    field_simp
  rw [he, Real.sinh_arsinh]
  nlinarith [Real.sq_sqrt (latticeSymbol_nonneg k)]

theorem squared_frequency_error {CE : ℝ} (hCE : 0 ≤ CE) (k : Momentum) :
    0 ≤ CE ^ 2 * radius k ^ 2 - frequency CE k ^ 2 ∧
    CE ^ 2 * radius k ^ 2 - frequency CE k ^ 2 ≤ CE ^ 2 * radius k ^ 4 / 4 := by
  obtain ⟨hlo, hup⟩ := frequency_error hCE k
  have hf := frequency_nonneg hCE k
  have hr := radius_nonneg k
  have hq := mul_nonneg hCE (radius_nonneg k)
  constructor
  · nlinarith [mul_nonneg hlo (add_nonneg hq hf)]
  · have h := mul_le_mul hup (show CE * radius k + frequency CE k ≤ 2 * CE * radius k by linarith)
      (add_nonneg hq hf) (by positivity : 0 ≤ CE * radius k ^ 3 / 8)
    nlinarith

theorem radius_scale {a : ℝ} (ha : 0 ≤ a) (k : Momentum) :
    radius (fun j => a * k j) = a * radius k := by
  have he : radius (fun j => a * k j) ^ 2 = (a * radius k) ^ 2 := by
    rw [radius_sq, mul_pow, radius_sq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_pow _ _ _
  have hleft := radius_nonneg (fun j => a * k j)
  have hright := mul_nonneg ha (radius_nonneg k)
  nlinarith

def angularFrequency (a CE hbar : ℝ) (p : Momentum) : ℝ :=
  frequency CE (fun j => a * p j) / hbar

def limitingSpeed (a CE hbar : ℝ) : ℝ := a * CE / hbar

theorem angularFrequency_error {a CE hbar : ℝ} (ha : 0 ≤ a) (hCE : 0 ≤ CE)
    (hh : 0 < hbar) (p : Momentum) :
    0 ≤ limitingSpeed a CE hbar * radius p - angularFrequency a CE hbar p ∧
    limitingSpeed a CE hbar * radius p - angularFrequency a CE hbar p ≤
      limitingSpeed a CE hbar * a ^ 2 * radius p ^ 3 / 8 := by
  obtain ⟨hl, hu⟩ := frequency_error hCE (fun j => a * p j)
  rw [radius_scale ha] at hl hu
  have h1 := div_nonneg hl hh.le
  have h2 := div_le_div_of_nonneg_right hu hh.le
  constructor
  · unfold limitingSpeed angularFrequency
    convert h1 using 1 <;> ring
  · unfold limitingSpeed angularFrequency
    convert h2 using 1 <;> ring

theorem limitingSpeed_of_tick {a CE hbar tau : ℝ} (hh : hbar ≠ 0)
    (hmatch : CE = hbar / tau) : limitingSpeed a CE hbar = a / tau := by
  rw [limitingSpeed, hmatch]
  field_simp

def phase (t w : ℝ) : ℂ := Complex.exp (Complex.I * ((-t * w : ℝ) : ℂ))

theorem exp_phase_lipschitz (x y : ℝ) :
    ‖Complex.exp (Complex.I * (x : ℂ)) - Complex.exp (Complex.I * (y : ℂ))‖ ≤ |x - y| := by
  have he : Complex.exp (Complex.I * (x : ℂ)) - Complex.exp (Complex.I * (y : ℂ)) =
      Complex.exp (Complex.I * (y : ℂ)) * (Complex.exp (Complex.I * ((x - y : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [he, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
  simpa only [Real.norm_eq_abs] using (Real.norm_exp_I_mul_ofReal_sub_one_le (x := x - y))

theorem phase_lipschitz (t w v : ℝ) : ‖phase t w - phase t v‖ ≤ |t| * |w - v| := by
  have h := exp_phase_lipschitz (-t * w) (-t * v)
  have he : -t * w - -t * v = -t * (w - v) := by ring
  simpa only [phase, he, abs_mul, abs_neg] using h

theorem native_phase_error {CE : ℝ} (hCE : 0 ≤ CE) (t : ℝ) (k : Momentum) :
    ‖phase t (frequency CE k) - phase t (CE * radius k)‖ ≤ |t| * CE * radius k ^ 3 / 8 := by
  obtain ⟨hl, hu⟩ := frequency_error hCE k
  have he : |frequency CE k - CE * radius k| = CE * radius k - frequency CE k := by
    rw [abs_of_nonpos (by linarith : frequency CE k - CE * radius k ≤ 0)]
    ring
  calc
    _ ≤ |t| * |frequency CE k - CE * radius k| := phase_lipschitz _ _ _
    _ ≤ _ := by rw [he]; nlinarith [mul_le_mul_of_nonneg_left hu (abs_nonneg t)]

theorem angular_phase_error {a CE hbar : ℝ} (ha : 0 ≤ a) (hCE : 0 ≤ CE)
    (hh : 0 < hbar) (t : ℝ) (p : Momentum) :
    ‖phase t (angularFrequency a CE hbar p) - phase t (limitingSpeed a CE hbar * radius p)‖ ≤
      |t| * limitingSpeed a CE hbar * a ^ 2 * radius p ^ 3 / 8 := by
  obtain ⟨hl, hu⟩ := angularFrequency_error ha hCE hh p
  have he : |angularFrequency a CE hbar p - limitingSpeed a CE hbar * radius p| =
      limitingSpeed a CE hbar * radius p - angularFrequency a CE hbar p := by
    rw [abs_of_nonpos (by linarith : angularFrequency a CE hbar p - limitingSpeed a CE hbar * radius p ≤ 0)]
    ring
  calc
    _ ≤ _ := phase_lipschitz t (angularFrequency a CE hbar p) (limitingSpeed a CE hbar * radius p)
    _ ≤ _ := by rw [he]; nlinarith [mul_le_mul_of_nonneg_left hu (abs_nonneg t)]

def totalRadius {n : ℕ} (k : Fin n → Momentum) : ℝ := ∑ i, radius (k i)

theorem sum_radius_cube_le {n : ℕ} (k : Fin n → Momentum) :
    (∑ i, radius (k i) ^ 3) ≤ totalRadius k ^ 3 := by
  have ht : 0 ≤ totalRadius k := Finset.sum_nonneg fun _ _ => radius_nonneg _
  have hi : ∀ i, radius (k i) ≤ totalRadius k := fun i =>
    Finset.single_le_sum (fun j _ => radius_nonneg (k j)) (Finset.mem_univ i)
  calc
    (∑ i, radius (k i) ^ 3) ≤ ∑ i, radius (k i) * totalRadius k ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      have hp := pow_le_pow_left₀ (radius_nonneg (k i)) (hi i) 2
      nlinarith [mul_le_mul_of_nonneg_left hp (radius_nonneg (k i))]
    _ = totalRadius k ^ 3 := by rw [← Finset.sum_mul]; unfold totalRadius; ring

theorem sector_frequency_error {CE : ℝ} (hCE : 0 ≤ CE) {n : ℕ} (k : Fin n → Momentum) :
    0 ≤ CE * totalRadius k - sectorEnergy CE n k ∧
    CE * totalRadius k - sectorEnergy CE n k ≤ CE * totalRadius k ^ 3 / 8 := by
  have he : CE * totalRadius k - sectorEnergy CE n k =
      ∑ i, (CE * radius (k i) - frequency CE (k i)) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; rfl
  rw [he]
  constructor
  · exact Finset.sum_nonneg fun i _ => (frequency_error hCE (k i)).1
  · calc
      _ ≤ ∑ i, CE * radius (k i) ^ 3 / 8 := Finset.sum_le_sum fun i _ => (frequency_error hCE (k i)).2
      _ = CE * (∑ i, radius (k i) ^ 3) / 8 := by rw [← Finset.sum_div, ← Finset.mul_sum]
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (sum_radius_cube_le k) hCE) (by norm_num)

theorem sector_phase_error {CE : ℝ} (hCE : 0 ≤ CE) (t : ℝ) {n : ℕ} (k : Fin n → Momentum) :
    ‖phase t (sectorEnergy CE n k) - phase t (CE * totalRadius k)‖ ≤
      |t| * CE * totalRadius k ^ 3 / 8 := by
  obtain ⟨hl, hu⟩ := sector_frequency_error hCE k
  have he : |sectorEnergy CE n k - CE * totalRadius k| = CE * totalRadius k - sectorEnergy CE n k := by
    rw [abs_of_nonpos (by linarith : sectorEnergy CE n k - CE * totalRadius k ≤ 0)]
    ring
  calc
    _ ≤ _ := phase_lipschitz t (sectorEnergy CE n k) (CE * totalRadius k)
    _ ≤ _ := by rw [he]; nlinarith [mul_le_mul_of_nonneg_left hu (abs_nonneg t)]

end

end RecognitionPhysics.Derivation.Foundation.NativePhotonCausalLimit
