import RecognitionPhysics.Derivation.Cost

/-!
# Identifying a luminosity profile

Write z = L / L₀ for luminosity in units of a positive reference.
The assumed shape is A z^s exp(−b(z−1)), with A > 0. A finite positive
cutoff corresponds to b = L₀ / L* > 0. The case b = 0 is a power law.
All three coefficients are free before the density readings are given.
-/

noncomputable section

namespace RecognitionPhysics.Derivation.Astrophysics.LuminosityProfile

open Real

/-- The parameters are log amplitude, exponent and inverse cutoff. -/
def logValue (p : ℝ × ℝ × ℝ) (z : ℝ) : ℝ :=
  p.1 + p.2.1 * log z - p.2.2 * (z - 1)

def density (p : ℝ × ℝ × ℝ) (z : ℝ) := exp (logValue p z)

theorem density_formula (a s b : ℝ) {z : ℝ} (hz : 0 < z) :
    density (a,s,b) z = exp a * z ^ s * exp (-(b * (z - 1))) := by
  simp only [density, logValue, sub_eq_add_neg, Real.exp_add, Real.rpow_def_of_pos hz]
  rw [mul_comm s]

theorem reference (p : ℝ × ℝ × ℝ) : density p 1 = exp p.1 := by
  simp [density, logValue]

/-- Predicted log densities at 1, u, v. -/
def sample (u v : ℝ) (p : ℝ × ℝ × ℝ) := (p.1, logValue p u, logValue p v)

theorem sample_iff (u v : ℝ) (p q : ℝ × ℝ × ℝ) :
    sample u v p = q ↔
      density p 1 = exp q.1 ∧ density p u = exp q.2.1 ∧ density p v = exp q.2.2 := by
  rcases q with ⟨a,b,c⟩
  rw [reference]
  simp [sample, density, Real.exp_injective.eq_iff]

/-- Positive when the middle point lies above the chord in log coordinates. -/
def bend (u v : ℝ) (q : ℝ × ℝ × ℝ) :=
  log v * (q.2.1 - q.1) - log u * (q.2.2 - q.1)

def det (u v : ℝ) := log u * (v - 1) - log v * (u - 1)

theorem det_pos {u v : ℝ} (hu : 1 < u) (hv : u < v) : 0 < det u v := by
  have up : 0 < u := by linarith
  have vp := up.trans hv
  have hlo := Real.log_lt_sub_one_of_pos (inv_pos.mpr up)
    (ne_of_lt ((inv_lt_one₀ up).mpr hu))
  rw [Real.log_inv] at hlo
  have hhi := Real.log_lt_sub_one_of_pos (div_pos vp up)
    (ne_of_gt ((one_lt_div up).mpr hv))
  rw [Real.log_div vp.ne.symm up.ne.symm] at hhi
  have a : u - 1 < u * log u := by
    have h := mul_lt_mul_of_pos_left hlo up
    rw [mul_sub, mul_inv_cancel₀ up.ne.symm] at h
    linarith
  have b : u * (log v - log u) < v - u := by
    have h := mul_lt_mul_of_pos_left hhi up
    rwa [mul_sub u (v / u), mul_div_cancel₀ _ up.ne.symm, mul_one] at h
  apply pos_of_mul_pos_right _ up.le
  unfold det
  linarith [mul_lt_mul_of_pos_right a (sub_pos.mpr hv),
    mul_lt_mul_of_pos_right b (sub_pos.mpr hu)]

theorem bend_sample (u v : ℝ) (p : ℝ × ℝ × ℝ) :
    bend u v (sample u v p) = det u v * p.2.2 := by
  simp only [bend, sample, logValue, det]
  ring_nf

def slope (u : ℝ) (q : ℝ × ℝ × ℝ) (b : ℝ) :=
  (q.2.1 - q.1 + b * (u - 1)) / log u

/-- Every inverse cutoff, including every positive one, fits two values. -/
theorem two_points {u : ℝ} (hu : 1 < u) (q : ℝ × ℝ × ℝ) (b : ℝ) :
    density (q.1, slope u q b, b) 1 = exp q.1 ∧
    density (q.1, slope u q b, b) u = exp q.2.1 := by
  rw [reference, density, Real.exp_injective.eq_iff]
  refine ⟨rfl, ?_⟩
  simp only [logValue, slope, div_mul_cancel₀ _ (Real.log_pos hu).ne.symm]
  ring_nf

theorem fit_iff {u : ℝ} (hu : 1 < u) (v : ℝ) (p q : ℝ × ℝ × ℝ) :
    sample u v p = q ↔
      p.1 = q.1 ∧ p.2.1 = slope u q p.2.2 ∧ det u v * p.2.2 = bend u v q := by
  have hlu := (Real.log_pos hu).ne.symm
  constructor
  · rintro rfl
    refine ⟨rfl, ?_, (bend_sample u v p).symm⟩
    simp only [slope, sample, logValue, eq_div_iff hlu]
    ring_nf
  · rintro ⟨h₀,h₁,h₂⟩
    have h : logValue p u = q.2.1 := by
      rw [logValue, h₀, h₁, slope, div_mul_cancel₀ _ hlu]
      ring_nf
    have he := (bend_sample u v p).trans h₂
    simp only [bend, sample, h, h₀] at he
    have hlast : logValue p v = q.2.2 := by
      apply mul_left_cancel₀ hlu
      linarith
    rw [sample, h₀, h, hlast]

def inferParams (u v : ℝ) (q : ℝ × ℝ × ℝ) :=
  let b := bend u v q / det u v
  (q.1, slope u q b, b)

theorem inverse_iff {u v : ℝ} (hu : 1 < u) (hv : u < v) (p q : ℝ × ℝ × ℝ) :
    sample u v p = q ↔ p = inferParams u v q := by
  rw [fit_iff hu]
  have hd := (det_pos hu hv).ne.symm
  constructor
  · rintro ⟨ha,hs,hb⟩
    have h : p.2.2 = bend u v q / det u v := by
      rw [eq_div_iff hd, mul_comm, hb]
    exact Prod.ext ha (Prod.ext (hs.trans (congrArg (slope u q) h)) h)
  · rintro rfl
    exact ⟨rfl,rfl,mul_div_cancel₀ _ hd⟩

theorem finite_cutoff_iff {u v : ℝ} (hu : 1 < u) (hv : u < v) (q : ℝ × ℝ × ℝ) :
    (∃! p : ℝ × ℝ × ℝ, 0 < p.2.2 ∧ sample u v p = q) ↔ 0 < bend u v q := by
  constructor
  · rintro ⟨p,⟨hp,rfl⟩,_⟩
    rw [bend_sample]
    exact mul_pos (det_pos hu hv) hp
  · intro h
    exact ⟨inferParams u v q, ⟨div_pos h (det_pos hu hv), (inverse_iff hu hv _ _).mpr rfl⟩,
      fun p hp => (inverse_iff hu hv p q).mp hp.2⟩

theorem power_iff {u v : ℝ} (hu : 1 < u) (hv : u < v) (q : ℝ × ℝ × ℝ) :
    (∃! p : ℝ × ℝ × ℝ, p.2.2 = 0 ∧ sample u v p = q) ↔ bend u v q = 0 := by
  constructor
  · rintro ⟨p,⟨hp,rfl⟩,_⟩
    rw [bend_sample, hp, mul_zero]
  · intro h
    exact ⟨inferParams u v q, ⟨by simp [inferParams, h], (inverse_iff hu hv _ _).mpr rfl⟩,
      fun p hp => (inverse_iff hu hv p q).mp hp.2⟩

end RecognitionPhysics.Derivation.Astrophysics.LuminosityProfile

end
