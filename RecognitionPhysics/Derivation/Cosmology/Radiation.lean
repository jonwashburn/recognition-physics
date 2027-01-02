import RecognitionPhysics.Cosmology.EntropyPerPhoton

/-!
# The moments entering the ideal photon and fermion densities

Positive temperatures and the two occupation functions are inputs.
The gamma integral and an absolutely convergent series give the moments.
-/

namespace RecognitionPhysics.Derivation.Cosmology.Radiation
open MeasureTheory Set Real
open RecognitionPhysics.Cosmology.EntropyPerPhoton

noncomputable section

/-- Radial Bose integrand for zero chemical potential. -/
def bose (k : ℕ) (T x : ℝ) : ℝ := x ^ k / (exp (x / T) - 1)

/-- Radial Fermi integrand for zero chemical potential. -/
def fermi (k : ℕ) (T x : ℝ) : ℝ := x ^ k / (exp (x / T) + 1)

/-- The positive exponential terms, starting at n + 1. -/
def mode (k : ℕ) (T : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  x ^ k * exp (-(((n : ℝ) + 1) / T * x))

theorem expansion {T x : ℝ} (hT : 0 < T) (hx : 0 < x) (k : ℕ) :
    HasSum (fun n => mode k T n x) (bose k T x) := by
  have h := div_pos hx hT
  have hz := Real.exp_pos (-(x / T))
  have h1 := Real.one_lt_exp_iff.mpr h
  have hg := (hasSum_geometric_of_lt_one hz.le
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr h))).mul_left (x ^ k * exp (-(x / T)))
  have hn := Real.exp_pos (x / T)
  have hsum : (x ^ k * exp (-(x / T))) * (1 - exp (-(x / T)))⁻¹ = bose k T x := by
    unfold bose
    rw [Real.exp_neg]
    have hn' : exp (x / T) - 1 ≠ 0 := (sub_pos.mpr h1).ne'
    have hs : 1 - (exp (x / T))⁻¹ ≠ 0 :=
      (sub_pos.mpr (inv_lt_one_of_one_lt₀ h1)).ne'
    field_simp
  rw [hsum] at hg
  apply hg.congr_fun
  intro n
  rw [mode, mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
  congr 2
  ring

theorem integral_mode {T : ℝ} (hT : 0 < T) (k n : ℕ) :
    ∫ x : ℝ in Ioi 0, mode k T n x =
      (k.factorial : ℝ) * T ^ (k + 1) * (1 / ((n : ℝ) + 1) ^ (k + 1)) := by
  have h : 0 < (k : ℝ) + 1 := by positivity
  have hr : 0 < ((n : ℝ) + 1) / T := by positivity
  have e := Real.integral_rpow_mul_exp_neg_mul_Ioi h hr
  simp only [add_sub_cancel_right, Real.rpow_natCast, Real.Gamma_nat_eq_factorial] at e
  unfold mode
  rw [e, ← Nat.cast_succ k, Real.rpow_natCast, one_div, inv_div, div_pow, Nat.succ_eq_add_one]
  exact (mul_comm _ _).trans (by rw [div_eq_mul_inv, one_div, mul_assoc])

theorem mode_integrable {T : ℝ} (hT : 0 < T) (k n : ℕ) :
    IntegrableOn (mode k T n) (Ioi 0) := by
  by_contra he
  have e := integral_mode hT k n
  rw [integral_undef he] at e
  have hp : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  exact (ne_of_lt (by positivity)) e

/-- A positive Dirichlet sum supplies the Bose moment by absolute integrability. -/
theorem moment {T z : ℝ} (hT : 0 < T) (k : ℕ)
    (hz : HasSum (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ (k + 1)) z) :
    ∫ x : ℝ in Ioi 0, bose k T x = (k.factorial : ℝ) * T ^ (k + 1) * z := by
  let C := (k.factorial : ℝ) * T ^ (k + 1)
  have sums : HasSum (fun n => ∫ x : ℝ in Ioi 0, mode k T n x) (C * z) := by
    simpa only [C, integral_mode hT] using hz.mul_left C
  have series : Summable (fun n => ∫ x : ℝ in Ioi 0, ‖mode k T n x‖) := by
    apply sums.summable.congr
    intro n
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    have hx' : 0 < x := hx
    exact (Real.norm_of_nonneg (by unfold mode; positivity : 0 ≤ mode k T n x)).symm
  have hs := hasSum_integral_of_summable_integral_norm
    (μ := volume.restrict (Ioi 0)) (F := mode k T) (mode_integrable hT k) series
  have eq : ∫ x : ℝ in Ioi 0, bose k T x =
      ∫ x : ℝ in Ioi 0, ∑' n, mode k T n x := by
    apply setIntegral_congr_fun measurableSet_Ioi
    exact fun x hx => (expansion hT hx k).tsum_eq.symm
  exact eq.trans (hs.unique sums)

theorem zeta_four :
    HasSum (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ (3 + 1 : ℕ)) (Real.pi ^ 4 / 90) := by
  simpa using (hasSum_nat_add_iff' 1).mpr hasSum_zeta_four

theorem bose_number {T : ℝ} (hT : 0 < T) :
    ∫ x : ℝ in Ioi 0, bose 2 T x = 2 * zeta3 * T ^ 3 := by
  have e := moment (z := zeta3) hT 2 zeta3_summable.hasSum
  rw [e]
  norm_num [Nat.factorial]
  ring

theorem bose_energy {T : ℝ} (hT : 0 < T) :
    ∫ x : ℝ in Ioi 0, bose 3 T x = Real.pi ^ 4 / 15 * T ^ 4 := by
  rw [moment hT 3 zeta_four]
  norm_num [Nat.factorial]
  ring

theorem bose_energy_integrable {T : ℝ} (hT : 0 < T) :
    IntegrableOn (bose 3 T) (Ioi 0) := by
  by_contra he
  have e := bose_energy hT
  rw [integral_undef he] at e
  exact (ne_of_lt (by positivity)) e

/-- No interchange of a conditionally converging alternating series is needed. -/
theorem split {T x : ℝ} (hT : 0 < T) (hx : 0 < x) (k : ℕ) :
    fermi k T x = bose k T x - 2 * bose k (T / 2) x := by
  have ht := Real.one_lt_exp_iff.mpr (div_pos hx hT)
  have he : exp (x / (T / 2)) = exp (x / T) ^ 2 := by
    rw [show x / (T / 2) = x / T + x / T by ring, Real.exp_add, sq]
  have hp : 0 < exp (x / T) - 1 := by linarith
  have hu : 0 < exp (x / T) ^ 2 - 1 := by nlinarith
  unfold fermi bose
  rw [he]
  field_simp
  ring

theorem fermi_energy {T : ℝ} (hT : 0 < T) :
    ∫ x : ℝ in Ioi 0, fermi 3 T x = (fermionWeight : ℝ) * ∫ x : ℝ in Ioi 0, bose 3 T x := by
  have hh : 0 < T / 2 := by positivity
  have h : ∫ x : ℝ in Ioi 0, fermi 3 T x =
      ∫ x : ℝ in Ioi 0, bose 3 T x - 2 * bose 3 (T / 2) x := by
    exact setIntegral_congr_fun measurableSet_Ioi (fun x hx => split hT hx 3)
  rw [h, integral_sub (bose_energy_integrable hT)
    ((bose_energy_integrable hh).const_mul 2), integral_const_mul,
    bose_energy hT, bose_energy hh]
  norm_num [fermionWeight]
  ring

end

end RecognitionPhysics.Derivation.Cosmology.Radiation
