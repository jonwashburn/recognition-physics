import RecognitionPhysics.Derivation.Constants.CorrectionCapacity

/-!
# Geometric decay of individual coefficients

At order n+1+k the bound on each entry is c r^k.
The capacity of the entire row has ratio 102 r.
-/

namespace RecognitionPhysics.Derivation.Constants.CorrectionEnvelope

noncomputable section

def geometric (c r : ℝ) (k : ℕ) : ℝ := c * r ^ k

def radius (n : ℕ) (c r : ℝ) : ℝ :=
  102 ^ (n+1) * c / (1 - 102*r)

variable {n : ℕ} {p : Rows} {c r g x : ℝ}

theorem geometric_capacity (n : ℕ) (c r : ℝ) :
    capacity n (geometric c r) = fun k => (102 ^ (n+1) * c) * (102*r)^k := by
  funext k
  rw [capacity, geometric, pow_add, mul_pow]
  ring

theorem geometric_sum (n : ℕ) (c : ℝ) (hr : 0 ≤ r) (hd : 102*r < 1) :
    HasSum (capacity n (geometric c r)) (radius n c r) := by
  rw [geometric_capacity, radius, div_eq_mul_inv]
  exact (hasSum_geometric_of_lt_one (by positivity) hd).mul_left _

theorem geometric_nonneg (hc : 0 ≤ c) (hr : 0 ≤ r) (k : ℕ) :
    0 ≤ geometric c r k := mul_nonneg hc (pow_nonneg hr k)

/-- This includes equality at the transition and the zero cap. -/
theorem geometric_freedom_iff (n : ℕ) (p : Rows) (g : ℝ)
    (hc : 0 ≤ c) (hr : 0 ≤ r) :
    (∀ x, Limited n p (geometric c r) g x) ↔ 0 < c ∧ 1 ≤ 102*r := by
  rw [all_targets_iff n p g (geometric_nonneg hc hr), geometric_capacity]
  rcases hc.eq_or_lt with h | h
  · subst c
    simp
    exact hasSum_zero.summable
  · rw [summable_mul_left_iff (by positivity : (102:ℝ) ^ (n+1) * c ≠ 0),
      summable_geometric_iff_norm_lt_one, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ 102*r), not_lt]
    exact ⟨fun hh => ⟨h,hh⟩, And.right⟩

/-- The least cap at the first free order in the summable regime. -/
def required (n : ℕ) (r residual : ℝ) : ℝ :=
  |residual| * (1 - 102*r) / 102 ^ (n+1)

theorem geometric_iff (hc : 0 ≤ c) (hr : 0 ≤ r) (hd : 102*r < 1) :
    Limited n p (geometric c r) g x ↔
      required n r (x - partialValue n p g) ≤ c := by
  rw [magnitude_iff (geometric_nonneg hc hr) (geometric_sum n c hr hd),
    radius, required, le_div_iff₀ (sub_pos.mpr hd), div_le_iff₀ (by positivity)]
  rw [mul_comm c]

theorem minimum_attained (n : ℕ) (p : Rows) (g x : ℝ)
    (hr : 0 ≤ r) (hd : 102*r < 1) :
    IsLeast {c : ℝ | 0 ≤ c ∧ Limited n p (geometric c r) g x}
      (required n r (x - partialValue n p g)) := by
  have h : 0 ≤ required n r (x - partialValue n p g) :=
    div_nonneg (mul_nonneg (abs_nonneg _) (sub_nonneg.mpr hd.le)) (by positivity)
  exact ⟨⟨h,(geometric_iff h hr hd).mpr le_rfl⟩,
    fun _ hn => (geometric_iff hn.1 hr hd).mp hn.2⟩

theorem zero_cap_iff (r : ℝ) :
    Limited n p (geometric 0 r) g x ↔ x = partialValue n p g := by
  have h : HasSum (capacity n (geometric 0 r)) 0 := by
    rw [geometric_capacity]
    simp only [mul_zero, zero_mul]
    exact hasSum_zero
  rw [magnitude_iff (fun k => by simp [geometric]) h, abs_nonpos_iff, sub_eq_zero]

end
end RecognitionPhysics.Derivation.Constants.CorrectionEnvelope
