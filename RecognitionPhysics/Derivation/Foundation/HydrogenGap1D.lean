import RecognitionPhysics.Derivation.Foundation.HydrogenGapRadial

namespace RecognitionPhysics.Derivation.Foundation.HydrogenGap1D

open MeasureTheory Set Real Filter Topology intervalIntegral
open RecognitionPhysics.Derivation.Foundation.HydrogenGapRadial

noncomputable section

theorem abs_sub_le' (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  have := abs_add_le a (-b); rwa [abs_neg, ← sub_eq_add_neg] at this

theorem bound3 {x y c B : ℝ} (hx : |x| ≤ B) (hy : |y| ≤ B) (hc : |c| ≤ 1) :
    |x - 2 * c * y| ≤ B + 2 * B := by
  have h1 : |2 * c * y| ≤ 2 * B := by
    rw [abs_mul, abs_mul, abs_two]
    have := abs_nonneg y
    have := abs_nonneg c
    nlinarith
  calc |x - 2 * c * y| ≤ |x| + |2 * c * y| := abs_sub_le' _ _
    _ ≤ B + 2 * B := by linarith

theorem hasDerivAt_sq {g : ℝ → ℝ} {g' x : ℝ} (h : HasDerivAt g g' x) :
    HasDerivAt (fun y => g y ^ 2) (2 * g x * g') x := by
  have := h.mul h
  have e : (fun y => g y ^ 2) = fun y => g y * g y := by funext y; ring
  rw [e]; convert this using 1; ring

theorem l1_radial {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) {R : ℝ} (hR : 0 ≤ R) (hgR : g R = 0) :
    0 ≤ ∫ r in (0 : ℝ)..R, (((deriv g r + g r) ^ 2 - 3 / 4 * g r ^ 2) * r ^ 2 + 2 * g r ^ 2) := by
  have hd : ∀ r, HasDerivAt g (deriv g r) r := fun r =>
    ((hg.differentiable (by norm_num)) r).hasDerivAt
  have hdc : Continuous (deriv g) := hg.continuous_deriv le_rfl
  have hgc : Continuous g := hg.continuous
  set F : ℝ → ℝ := fun r => (r ^ 2 / 2 + r) * g r ^ 2 with hFdef
  have hF : ∀ r, HasDerivAt F ((r + 1) * g r ^ 2 + (r ^ 2 / 2 + r) * (2 * g r * deriv g r)) r := by
    intro r
    have h1 : HasDerivAt (fun r : ℝ => r ^ 2 / 2 + r) (r + 1) r := by
      have := (((hasDerivAt_id' r).mul (hasDerivAt_id' r)).div_const 2).add (hasDerivAt_id' r)
      have e : (fun r : ℝ => r ^ 2 / 2 + r) = fun x => x * x / 2 + x := by funext x; ring
      rw [e]; convert this using 1; ring
    exact h1.mul (hasDerivAt_sq (hd r))
  have key : ∀ r, ((deriv g r + g r) ^ 2 - 3 / 4 * g r ^ 2) * r ^ 2 + 2 * g r ^ 2 =
      (r * deriv g r + (r / 2 - 1) * g r) ^ 2 +
        ((r + 1) * g r ^ 2 + (r ^ 2 / 2 + r) * (2 * g r * deriv g r)) := fun r => by ring
  have hc1 : Continuous fun r => (r * deriv g r + (r / 2 - 1) * g r) ^ 2 := by fun_prop
  have hc2 : Continuous fun r => (r + 1) * g r ^ 2 + (r ^ 2 / 2 + r) * (2 * g r * deriv g r) := by
    fun_prop
  have h0 : 0 ≤ ∫ r in (0 : ℝ)..R, (r * deriv g r + (r / 2 - 1) * g r) ^ 2 :=
    intervalIntegral.integral_nonneg hR (fun r _ => sq_nonneg _)
  have hFR : F R = 0 := by simp [hFdef, hgR]
  have hF0 : F 0 = 0 := by simp [hFdef]
  have hsplit : ∫ r in (0 : ℝ)..R, (((deriv g r + g r) ^ 2 - 3 / 4 * g r ^ 2) * r ^ 2 + 2 * g r ^ 2) =
      (∫ r in (0 : ℝ)..R, (r * deriv g r + (r / 2 - 1) * g r) ^ 2) +
        ∫ r in (0 : ℝ)..R, ((r + 1) * g r ^ 2 + (r ^ 2 / 2 + r) * (2 * g r * deriv g r)) := by
    rw [← intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
    exact intervalIntegral.integral_congr (fun r _ => key r)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := R)
    (fun r _ => hF r) (hc2.intervalIntegrable _ _)
  rw [hsplit, hftc, hFR, hF0]
  linarith

theorem sin_bound {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (h0 : g 0 = 0) (hπ : g π = 0) :
    ∃ M, 0 ≤ M ∧ ∀ θ ∈ Icc 0 π, |g θ| ≤ M * sin θ := by
  have hp := pi_pos
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := π)).exists_bound_of_continuousOn
    (hg.continuous_deriv le_rfl).continuousOn
  have hC0 : 0 ≤ C := le_trans (norm_nonneg _) (hC 0 ⟨le_rfl, hp.le⟩)
  have hdiff : ∀ x ∈ Icc (0 : ℝ) π, DifferentiableAt ℝ g x := fun x _ =>
    (hg.differentiable (by norm_num)) x
  have hlip : ∀ x ∈ Icc (0 : ℝ) π, ∀ y ∈ Icc (0 : ℝ) π, |g y - g x| ≤ C * |y - x| :=
    fun x hx y hy => by
      have := (convex_Icc (0 : ℝ) π).norm_image_sub_le_of_norm_deriv_le hdiff hC hx hy
      simpa [Real.norm_eq_abs] using this
  refine ⟨C * (π / 2), by positivity, fun θ hθ => ?_⟩
  have e : ∀ x : ℝ, π / 2 * (2 / π * x) = x := fun x => by field_simp
  rcases le_total θ (π / 2) with h | h
  · have h1 := hlip 0 ⟨le_rfl, hp.le⟩ θ hθ
    rw [h0, sub_zero, sub_zero, abs_of_nonneg hθ.1] at h1
    have h2 := mul_le_sin hθ.1 h
    calc |g θ| ≤ C * θ := h1
      _ = C * (π / 2 * (2 / π * θ)) := by rw [e]
      _ ≤ C * (π / 2 * sin θ) := by gcongr
      _ = C * (π / 2) * sin θ := by ring
  · have h1 := hlip π ⟨hp.le, le_rfl⟩ θ hθ
    rw [hπ, sub_zero, abs_of_nonpos (by linarith [hθ.2] : θ - π ≤ 0)] at h1
    have h2 := mul_le_sin (by linarith [hθ.2] : 0 ≤ π - θ) (by linarith)
    rw [sin_pi_sub] at h2
    calc |g θ| ≤ C * (-(θ - π)) := h1
      _ = C * (π / 2 * (2 / π * (π - θ))) := by rw [e]; ring
      _ ≤ C * (π / 2 * sin θ) := by gcongr
      _ = C * (π / 2) * sin θ := by ring

theorem meridian {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (h0 : g 0 = 0) (hπ : g π = 0) :
    IntervalIntegrable (fun θ => g θ ^ 2 / sin θ) volume 0 π ∧
    2 * ∫ θ in (0 : ℝ)..π, sin θ * g θ ^ 2 ≤
      (∫ θ in (0 : ℝ)..π, sin θ * deriv g θ ^ 2) + ∫ θ in (0 : ℝ)..π, g θ ^ 2 / sin θ := by
  have hp := pi_pos
  have hgc : Continuous g := hg.continuous
  have hdc : Continuous (deriv g) := hg.continuous_deriv le_rfl
  have hd : ∀ θ, HasDerivAt g (deriv g θ) θ := fun θ =>
    ((hg.differentiable (by norm_num)) θ).hasDerivAt
  obtain ⟨M, hM0, hM⟩ := sin_bound hg h0 hπ
  have hI : IntervalIntegrable (fun θ => g θ ^ 2 / sin θ) volume 0 π := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hp.le]
    refine Measure.integrableOn_of_bounded (M := M ^ 2) (by simp)
      ((hgc.pow 2).measurable.div continuous_sin.measurable).aestronglyMeasurable ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun θ hθ => ?_
    have hs0 : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi hθ.1.le hθ.2
    have hs1 : sin θ ≤ 1 := sin_le_one θ
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg hs0, abs_of_nonneg (sq_nonneg _)]
    rcases hs0.lt_or_eq with hs | hs
    · rw [div_le_iff₀ hs]
      have hb := hM θ (Ioc_subset_Icc_self hθ)
      have : g θ ^ 2 ≤ (M * sin θ) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
      nlinarith
    · rw [← hs, div_zero]; positivity
  refine ⟨hI, ?_⟩
  set D : ℝ → ℝ := fun θ => -(sin θ) * g θ ^ 2 + cos θ * (2 * g θ * deriv g θ) with hDdef
  have hDc : Continuous D := by rw [hDdef]; fun_prop
  have hFD : ∀ θ, HasDerivAt (fun θ => cos θ * g θ ^ 2) (D θ) θ := fun θ =>
    (hasDerivAt_cos θ).mul (hasDerivAt_sq (hd θ))
  have hDint : ∫ θ in (0 : ℝ)..π, D θ = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hFD θ)
      (hDc.intervalIntegrable _ _)]
    simp [h0, hπ]
  have hA : IntervalIntegrable (fun θ => sin θ * deriv g θ ^ 2) volume 0 π :=
    (by fun_prop : Continuous fun θ => sin θ * deriv g θ ^ 2).intervalIntegrable _ _
  have hC : IntervalIntegrable (fun θ => 2 * sin θ * g θ ^ 2) volume 0 π :=
    (by fun_prop : Continuous fun θ => 2 * sin θ * g θ ^ 2).intervalIntegrable _ _
  have hL : IntervalIntegrable
      (fun θ => sin θ * deriv g θ ^ 2 + g θ ^ 2 / sin θ - 2 * sin θ * g θ ^ 2) volume 0 π :=
    (hA.add hI).sub hC
  have hpt : ∀ θ ∈ Icc (0 : ℝ) π,
      D θ ≤ sin θ * deriv g θ ^ 2 + g θ ^ 2 / sin θ - 2 * sin θ * g θ ^ 2 := by
    intro θ hθ
    rcases eq_or_lt_of_le hθ.1 with h | h
    · subst h; simp [hDdef, h0]
    rcases eq_or_lt_of_le hθ.2 with h' | h'
    · subst h'; simp [hDdef, hπ]
    have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi h h'
    have hsc := sin_sq_add_cos_sq θ
    have e : sin θ * deriv g θ ^ 2 + g θ ^ 2 / sin θ - 2 * sin θ * g θ ^ 2 - D θ =
        (sin θ * deriv g θ - cos θ * g θ) ^ 2 / sin θ +
          g θ ^ 2 * (1 - sin θ ^ 2 - cos θ ^ 2) / sin θ := by
      rw [hDdef]; field_simp; ring
    have h1 : 1 - sin θ ^ 2 - cos θ ^ 2 = 0 := by linarith
    rw [h1, mul_zero, zero_div, add_zero] at e
    have : 0 ≤ (sin θ * deriv g θ - cos θ * g θ) ^ 2 / sin θ := by positivity
    linarith
  have hmono := intervalIntegral.integral_mono_on hp.le (hDc.intervalIntegrable _ _) hL hpt
  have hsum : ∫ θ in (0 : ℝ)..π, (sin θ * deriv g θ ^ 2 + g θ ^ 2 / sin θ - 2 * sin θ * g θ ^ 2) =
      (∫ θ in (0 : ℝ)..π, sin θ * deriv g θ ^ 2) + (∫ θ in (0 : ℝ)..π, g θ ^ 2 / sin θ) -
        2 * ∫ θ in (0 : ℝ)..π, sin θ * g θ ^ 2 := by
    calc ∫ θ in (0 : ℝ)..π, (sin θ * deriv g θ ^ 2 + g θ ^ 2 / sin θ - 2 * sin θ * g θ ^ 2)
        = (∫ θ in (0 : ℝ)..π, (sin θ * deriv g θ ^ 2 + g θ ^ 2 / sin θ)) -
            ∫ θ in (0 : ℝ)..π, 2 * sin θ * g θ ^ 2 :=
          intervalIntegral.integral_sub (hA.add hI) hC
      _ = (∫ θ in (0 : ℝ)..π, sin θ * deriv g θ ^ 2) + (∫ θ in (0 : ℝ)..π, g θ ^ 2 / sin θ) -
            ∫ θ in (0 : ℝ)..π, 2 * (sin θ * g θ ^ 2) := by
          rw [intervalIntegral.integral_add hA hI]
          congr 1
          exact intervalIntegral.integral_congr (fun θ _ => by beta_reduce; ring)
      _ = _ := by rw [intervalIntegral.integral_const_mul]
  rw [hDint, hsum] at hmono
  linarith

theorem dirichlet_k {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u) (a : ℝ) (ha : u a = 0) (hb : u (a + π) = 0)
    {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    k ^ 2 * ∫ φ in a..a + π, u φ ^ 2 ≤ ∫ φ in a..a + π, deriv u φ ^ 2 := by
  have hp := pi_pos
  have hab : a ≤ a + π := by linarith
  have hdc : Continuous (deriv u) := hu.continuous_deriv le_rfl
  have huc : Continuous u := hu.continuous
  have hd : ∀ φ, HasDerivAt u (deriv u φ) φ := fun φ =>
    ((hu.differentiable (by norm_num)) φ).hasDerivAt
  set c : ℝ := (1 - k) * π / 2 with hc
  have harg : ∀ φ ∈ uIcc a (a + π), 0 < k * (φ - a) + c ∧ k * (φ - a) + c < π := by
    intro φ hφ
    rw [uIcc_of_le hab] at hφ
    constructor
    · have : 0 ≤ k * (φ - a) := mul_nonneg hk0.le (by linarith [hφ.1])
      have : 0 < c := by rw [hc]; nlinarith
      linarith
    · have : k * (φ - a) ≤ k * π := by nlinarith [hφ.2]
      rw [hc]; nlinarith
  have hsin : ∀ φ ∈ uIcc a (a + π), 0 < sin (k * (φ - a) + c) := fun φ hφ =>
    sin_pos_of_pos_of_lt_pi (harg φ hφ).1 (harg φ hφ).2
  set t : ℝ → ℝ := fun φ => k * cos (k * (φ - a) + c) / sin (k * (φ - a) + c) with htdef
  have hargd : ∀ φ, HasDerivAt (fun φ => k * (φ - a) + c) k φ := fun φ => by
    have := (((hasDerivAt_id' φ).sub_const a).const_mul k).add_const c
    convert this using 1; ring
  have ht : ∀ φ ∈ uIcc a (a + π), HasDerivAt t (-(k ^ 2) - t φ ^ 2) φ := by
    intro φ hφ
    have hs := (hsin φ hφ).ne'
    have := (((hargd φ).cos).const_mul k).div (hargd φ).sin hs
    convert this using 1
    simp only [htdef]
    field_simp
  have htc : ContinuousOn t (uIcc a (a + π)) := fun φ hφ =>
    (ht φ hφ).continuousAt.continuousWithinAt
  have hI1 : IntervalIntegrable (fun φ => (deriv u φ - t φ * u φ) ^ 2) volume a (a + π) :=
    ((hdc.continuousOn.sub (htc.mul huc.continuousOn)).pow 2).intervalIntegrable
  have hI2 : IntervalIntegrable
      (fun φ => (-(k ^ 2) - t φ ^ 2) * u φ ^ 2 + t φ * (2 * u φ * deriv u φ)) volume a (a + π) :=
    (((continuousOn_const.sub (htc.pow 2)).mul (huc.continuousOn.pow 2)).add
      (htc.mul ((continuousOn_const.mul huc.continuousOn).mul hdc.continuousOn))).intervalIntegrable
  have hd2 : IntervalIntegrable (fun φ => deriv u φ ^ 2) volume a (a + π) :=
    (hdc.pow 2).intervalIntegrable _ _
  have hu2 : IntervalIntegrable (fun φ => u φ ^ 2) volume a (a + π) :=
    (huc.pow 2).intervalIntegrable _ _
  have hsplit : ∫ φ in a..a + π, (deriv u φ ^ 2 - k ^ 2 * u φ ^ 2) =
      (∫ φ in a..a + π, (deriv u φ - t φ * u φ) ^ 2) +
        ∫ φ in a..a + π, ((-(k ^ 2) - t φ ^ 2) * u φ ^ 2 + t φ * (2 * u φ * deriv u φ)) := by
    rw [← intervalIntegral.integral_add hI1 hI2]
    exact intervalIntegral.integral_congr (fun φ _ => by beta_reduce; ring)
  have hsq : 0 ≤ ∫ φ in a..a + π, (deriv u φ - t φ * u φ) ^ 2 :=
    intervalIntegral.integral_nonneg hab (fun φ _ => sq_nonneg _)
  have hF : ∫ φ in a..a + π, ((-(k ^ 2) - t φ ^ 2) * u φ ^ 2 + t φ * (2 * u φ * deriv u φ)) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun φ => t φ * u φ ^ 2)
      (fun φ hφ => (ht φ hφ).mul (hasDerivAt_sq (hd φ))) hI2]
    simp [ha, hb]
  have hlin : ∫ φ in a..a + π, (deriv u φ ^ 2 - k ^ 2 * u φ ^ 2) =
      (∫ φ in a..a + π, deriv u φ ^ 2) - k ^ 2 * ∫ φ in a..a + π, u φ ^ 2 := by
    rw [intervalIntegral.integral_sub hd2 (hu2.const_mul _), intervalIntegral.integral_const_mul]
  linarith

theorem dirichlet {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u) (a : ℝ) (ha : u a = 0) (hb : u (a + π) = 0) :
    ∫ φ in a..a + π, u φ ^ 2 ≤ ∫ φ in a..a + π, deriv u φ ^ 2 := by
  have ht := (((continuous_pow 2).mul
    (continuous_const (y := ∫ φ in a..a + π, u φ ^ 2))).tendsto 1).mono_left
    (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
  have hev : ∀ᶠ k in 𝓝[<] (1 : ℝ),
      k ^ 2 * (∫ φ in a..a + π, u φ ^ 2) ≤ ∫ φ in a..a + π, deriv u φ ^ 2 := by
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with k hk
    exact dirichlet_k hu a ha hb hk.1 hk.2
  have := le_of_tendsto ht hev
  simpa using this

theorem periodic_deriv {h : ℝ → ℝ} {T : ℝ} (hh : Differentiable ℝ h) (hper : Function.Periodic h T) :
    Function.Periodic (deriv h) T := fun φ => by
  have h1 : HasDerivAt (fun x => h (x + T)) (deriv h (φ + T)) φ :=
    (hh (φ + T)).hasDerivAt.comp_add_const φ T
  have e : (fun x => h (x + T)) = h := funext hper
  rw [e] at h1
  exact h1.deriv.symm

theorem wirtinger {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h) (hper : Function.Periodic h (2 * π))
    (hmean : ∫ φ in (-π)..π, h φ = 0) :
    ∫ φ in (-π)..π, h φ ^ 2 ≤ ∫ φ in (-π)..π, deriv h φ ^ 2 := by
  have hp := pi_pos
  have hc : Continuous h := hh.continuous
  have hdiff : Differentiable ℝ h := hh.differentiable (by norm_num)
  have hdc : Continuous (deriv h) := hh.continuous_deriv le_rfl
  set k : ℝ → ℝ := fun φ => h φ - h (φ + π) with hkdef
  have hk : Continuous k := by rw [hkdef]; fun_prop
  have h2π : h (2 * π) = h 0 := by simpa using hper 0
  have hkπ : k π = -k 0 := by
    simp only [hkdef, zero_add]
    rw [show π + π = 2 * π by ring, h2π]; ring
  obtain ⟨φ0, -, hkφ0⟩ : ∃ φ0 ∈ uIcc 0 π, k φ0 = 0 := by
    have hmem : (0 : ℝ) ∈ uIcc (k 0) (k π) := by
      rw [hkπ, mem_uIcc]
      rcases le_total 0 (k 0) with h | h
      · right; constructor <;> linarith
      · left; constructor <;> linarith
    obtain ⟨φ0, hφ0, he⟩ := intermediate_value_uIcc (a := 0) (b := π) hk.continuousOn hmem
    exact ⟨φ0, hφ0, he⟩
  set c := h φ0 with hcdef
  have hcπ : h (φ0 + π) = c := by simp only [hkdef] at hkφ0; linarith [hcdef]
  have hc2π : h (φ0 + π + π) = c := by
    rw [hcdef, show φ0 + π + π = φ0 + 2 * π by ring]; exact hper φ0
  set u : ℝ → ℝ := fun φ => h φ - c with hudef
  have hu : ContDiff ℝ 1 u := hh.sub contDiff_const
  have hdu : ∀ φ, deriv u φ = deriv h φ := fun φ => by rw [hudef, deriv_sub_const]
  have hua : u φ0 = 0 := by simp [hudef, hcdef]
  have hub : u (φ0 + π) = 0 := by simp [hudef, hcπ]
  have hub' : u (φ0 + π + π) = 0 := by simp [hudef, hc2π]
  have d1 := dirichlet hu φ0 hua hub
  have d2 := dirichlet hu (φ0 + π) hub hub'
  have huc : Continuous u := hu.continuous
  have hduc : Continuous (deriv u) := hu.continuous_deriv le_rfl
  have hadd1 := intervalIntegral.integral_add_adjacent_intervals
    ((huc.pow 2).intervalIntegrable (μ := volume) φ0 (φ0 + π))
    ((huc.pow 2).intervalIntegrable (μ := volume) (φ0 + π) (φ0 + π + π))
  have hadd2 := intervalIntegral.integral_add_adjacent_intervals
    ((hduc.pow 2).intervalIntegrable (μ := volume) φ0 (φ0 + π))
    ((hduc.pow 2).intervalIntegrable (μ := volume) (φ0 + π) (φ0 + π + π))
  have hfull : ∫ φ in φ0..φ0 + 2 * π, u φ ^ 2 ≤ ∫ φ in φ0..φ0 + 2 * π, deriv u φ ^ 2 := by
    rw [show φ0 + 2 * π = φ0 + π + π by ring, ← hadd1, ← hadd2]
    linarith
  have hperu : Function.Periodic (fun φ => u φ ^ 2) (2 * π) := fun φ => by
    simp only [hudef, hper φ]
  have hperd : Function.Periodic (fun φ => deriv u φ ^ 2) (2 * π) := fun φ => by
    simp only [hdu, periodic_deriv hdiff hper φ]
  rw [hperu.intervalIntegral_add_eq φ0 (-π), hperd.intervalIntegral_add_eq φ0 (-π),
    show -π + 2 * π = π by ring] at hfull
  have hexp : ∫ φ in (-π)..π, u φ ^ 2 = (∫ φ in (-π)..π, h φ ^ 2) + 2 * π * c ^ 2 := by
    have i1 : IntervalIntegrable (fun φ => h φ ^ 2) volume (-π) π := (hc.pow 2).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun φ => -(2 * c) * h φ) volume (-π) π :=
      (hc.intervalIntegrable _ _).const_mul _
    have i3 : IntervalIntegrable (fun _ : ℝ => c ^ 2) volume (-π) π :=
      intervalIntegral.intervalIntegrable_const
    have i23 : IntervalIntegrable (fun φ => -(2 * c) * h φ + c ^ 2) volume (-π) π := i2.add i3
    calc ∫ φ in (-π)..π, u φ ^ 2
        = ∫ φ in (-π)..π, (h φ ^ 2 + (-(2 * c) * h φ + c ^ 2)) :=
          intervalIntegral.integral_congr (fun φ _ => by simp only [hudef]; ring)
      _ = (∫ φ in (-π)..π, h φ ^ 2) +
            ((∫ φ in (-π)..π, -(2 * c) * h φ) + ∫ φ in (-π)..π, c ^ 2) := by
          rw [intervalIntegral.integral_add i1 i23, intervalIntegral.integral_add i2 i3]
      _ = _ := by
          rw [intervalIntegral.integral_const_mul, hmean, intervalIntegral.integral_const]
          simp only [smul_eq_mul]; ring
  have hdd : ∫ φ in (-π)..π, deriv u φ ^ 2 = ∫ φ in (-π)..π, deriv h φ ^ 2 :=
    intervalIntegral.integral_congr (fun φ _ => by simp only [hdu])
  rw [hexp, hdd] at hfull
  have : 0 ≤ 2 * π * c ^ 2 := by positivity
  linarith

def Qs (g : ℝ → ℝ) (θ : ℝ) : ℝ := ∫ s in (0 : ℝ)..θ, g s * sin s

theorem hasDerivAt_Qs {g : ℝ → ℝ} (hg : Continuous g) (θ : ℝ) :
    HasDerivAt (Qs g) (g θ * sin θ) θ :=
  intervalIntegral.integral_hasDerivAt_right ((hg.mul continuous_sin).intervalIntegrable _ _)
    (hg.mul continuous_sin).aestronglyMeasurable.stronglyMeasurableAtFilter
    (hg.mul continuous_sin).continuousAt

theorem Qs_bound {g : ℝ → ℝ} (hg : Continuous g) {B : ℝ} (hB : ∀ θ ∈ Icc 0 π, |g θ| ≤ B)
    (hmean : Qs g π = 0) {θ : ℝ} (hθ : θ ∈ Icc 0 π) : |Qs g θ| ≤ B * sin θ ^ 2 := by
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0 ⟨le_rfl, pi_pos.le⟩)
  have hi : ∀ a b, IntervalIntegrable (fun s => g s * sin s) volume a b := fun a b =>
    (hg.mul continuous_sin).intervalIntegrable a b

  have h1 : |Qs g θ| ≤ B * (1 - cos θ) := by
    unfold Qs
    calc |∫ s in (0 : ℝ)..θ, g s * sin s| ≤ ∫ s in (0 : ℝ)..θ, B * sin s := by
          rw [← Real.norm_eq_abs]
          refine intervalIntegral.norm_integral_le_of_norm_le hθ.1 ?_
            ((continuous_const.mul continuous_sin).intervalIntegrable _ _)
          refine ae_of_all _ fun s hs => ?_
          have hs0 : 0 ≤ sin s := sin_nonneg_of_nonneg_of_le_pi hs.1.le (hs.2.trans hθ.2)
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hs0]
          exact mul_le_mul_of_nonneg_right (hB s ⟨hs.1.le, hs.2.trans hθ.2⟩) hs0
      _ = B * (1 - cos θ) := by
          rw [intervalIntegral.integral_const_mul, integral_sin, cos_zero]

  have h2 : |Qs g θ| ≤ B * (1 + cos θ) := by
    have hsplit : Qs g θ = -∫ s in θ..π, g s * sin s := by
      have := intervalIntegral.integral_add_adjacent_intervals (hi 0 θ) (hi θ π)
      unfold Qs at hmean ⊢; linarith
    rw [hsplit, abs_neg]
    calc |∫ s in θ..π, g s * sin s| ≤ ∫ s in θ..π, B * sin s := by
          rw [← Real.norm_eq_abs]
          refine intervalIntegral.norm_integral_le_of_norm_le hθ.2 ?_
            ((continuous_const.mul continuous_sin).intervalIntegrable _ _)
          refine ae_of_all _ fun s hs => ?_
          have hs0 : 0 ≤ sin s := sin_nonneg_of_nonneg_of_le_pi (hθ.1.trans hs.1.le) hs.2
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hs0]
          exact mul_le_mul_of_nonneg_right (hB s ⟨hθ.1.trans hs.1.le, hs.2⟩) hs0
      _ = B * (1 + cos θ) := by
          rw [intervalIntegral.integral_const_mul, integral_sin, cos_pi]; ring
  have hsc := sin_sq_add_cos_sq θ
  have hc1 := cos_le_one θ
  have hc2 := neg_one_le_cos θ
  rcases le_total 0 (cos θ) with hc | hc
  · calc |Qs g θ| ≤ B * (1 - cos θ) := h1
      _ ≤ B * sin θ ^ 2 := by
          apply mul_le_mul_of_nonneg_left _ hB0; nlinarith
  · calc |Qs g θ| ≤ B * (1 + cos θ) := h2
      _ ≤ B * sin θ ^ 2 := by
          apply mul_le_mul_of_nonneg_left _ hB0; nlinarith

theorem legendre {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hmean : ∫ θ in (0 : ℝ)..π, g θ * sin θ = 0) :
    2 * ∫ θ in (0 : ℝ)..π, g θ ^ 2 * sin θ ≤ ∫ θ in (0 : ℝ)..π, deriv g θ ^ 2 * sin θ := by
  have hp := pi_pos
  have hgc : Continuous g := hg.continuous
  have hdc : Continuous (deriv g) := hg.continuous_deriv le_rfl
  have hd : ∀ θ, HasDerivAt g (deriv g θ) θ := fun θ =>
    ((hg.differentiable (by norm_num)) θ).hasDerivAt
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := π)).exists_bound_of_continuousOn
    hgc.continuousOn
  have hB' : ∀ θ ∈ Icc 0 π, |g θ| ≤ B := fun θ hθ => by
    simpa [Real.norm_eq_abs] using hB θ hθ
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB' 0 ⟨le_rfl, hp.le⟩)
  have hQπ : Qs g π = 0 := hmean
  have hQ0 : Qs g 0 = 0 := by simp [Qs]
  have hQc : Continuous (Qs g) := continuous_iff_continuousAt.mpr fun θ =>
    (hasDerivAt_Qs hgc θ).continuousAt
  have hQb : ∀ θ ∈ Icc 0 π, |Qs g θ| ≤ B * sin θ ^ 2 := fun θ hθ => Qs_bound hgc hB' hQπ hθ

  set q : ℝ → ℝ := fun θ => Qs g θ / sin θ ^ 2 with hqdef
  have hqm : Measurable q := (hQc.measurable.div (continuous_sin.pow 2).measurable)
  have hqb : ∀ θ ∈ Icc 0 π, |q θ| ≤ B := by
    intro θ hθ
    rw [hqdef]; dsimp only
    rcases (sq_nonneg (sin θ)).lt_or_eq with hs | hs
    · rw [abs_div, abs_of_pos hs, div_le_iff₀ hs]; exact hQb θ hθ
    · rw [← hs, div_zero, abs_zero]; exact hB0
  have hQq : ∀ θ ∈ Icc 0 π, Qs g θ = q θ * sin θ ^ 2 := by
    intro θ hθ
    rw [hqdef]; dsimp only
    rcases (sq_nonneg (sin θ)).lt_or_eq with hs | hs
    · rw [div_mul_cancel₀ _ hs.ne']
    · have := hQb θ hθ
      rw [← hs, mul_zero] at this ⊢
      exact abs_nonpos_iff.mp this

  have hbdd : ∀ f : ℝ → ℝ, Measurable f → ∀ C, (∀ θ ∈ Icc 0 π, |f θ| ≤ C) →
      IntervalIntegrable f volume 0 π := by
    intro f hf C hC
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hp.le]
    refine Measure.integrableOn_of_bounded (M := C) (by simp) hf.aestronglyMeasurable ?_
    exact ae_restrict_of_forall_mem measurableSet_Ioc fun θ hθ => by
      rw [Real.norm_eq_abs]; exact hC θ (Ioc_subset_Icc_self hθ)
  have hsin_le : ∀ θ, |sin θ| ≤ 1 := fun θ => abs_sin_le_one θ
  have hcos_le : ∀ θ, |cos θ| ≤ 1 := fun θ => abs_cos_le_one θ

  set G : ℝ → ℝ := fun θ => 2 * cos θ * (Qs g θ ^ 2 / sin θ ^ 2) with hGdef
  set G' : ℝ → ℝ := fun θ => g θ ^ 2 * sin θ - 2 * q θ ^ 2 * sin θ ^ 3 -
    (g θ - 2 * cos θ * q θ) ^ 2 * sin θ with hG'def
  have hGd : ∀ θ ∈ Ioo 0 π, HasDerivAt G (G' θ) θ := by
    intro θ hθ
    have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
    have hs2 : sin θ ^ 2 ≠ 0 := pow_ne_zero 2 hs
    have h1 := hasDerivAt_sq (hasDerivAt_Qs hgc θ)
    have h2 := hasDerivAt_sq (hasDerivAt_sin θ)
    have h3 := ((hasDerivAt_cos θ).const_mul 2).mul (h1.div h2 hs2)
    convert h3 using 1
    rw [hG'def, hqdef]; dsimp only
    simp only [Pi.div_apply]
    field_simp
    ring
  have hGb : ∀ x ∈ Icc (0 : ℝ) π, |G x| ≤ 2 * B * |Qs g x| := by
    intro x hx
    have e : G x = 2 * cos x * Qs g x * q x := by rw [hGdef, hqdef]; dsimp only; ring
    rw [e, abs_mul, abs_mul, abs_mul, abs_two]
    have h1 := hcos_le x
    have h2 := hqb x hx
    have h3 := abs_nonneg (Qs g x)
    have h4 := abs_nonneg (cos x)
    have h5 := abs_nonneg (q x)
    nlinarith [mul_nonneg h3 h5, mul_nonneg h4 h3]
  have hend : ∀ x0 ∈ Icc (0 : ℝ) π, Qs g x0 = 0 → ContinuousWithinAt G (Icc 0 π) x0 := by
    intro x0 hx0 hQx0
    have hGx0 : G x0 = 0 := by
      have := hGb x0 hx0
      rw [hQx0, abs_zero, mul_zero] at this
      exact abs_nonpos_iff.mp this
    rw [ContinuousWithinAt, hGx0]
    have hT : Tendsto (fun x => 2 * B * |Qs g x|) (𝓝[Icc 0 π] x0) (𝓝 0) := by
      have := ((hQc.tendsto x0).abs.const_mul (2 * B)).mono_left
        (nhdsWithin_le_nhds (s := Icc (0 : ℝ) π))
      rwa [hQx0, abs_zero, mul_zero] at this
    refine squeeze_zero_norm' ?_ hT
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [Real.norm_eq_abs]; exact hGb x hx
  have hGcont : ContinuousOn G (Icc 0 π) := by
    intro θ hθ
    rcases eq_or_lt_of_le hθ.1 with h | h
    · rw [← h]; exact hend 0 ⟨le_rfl, hp.le⟩ hQ0
    rcases eq_or_lt_of_le hθ.2 with h' | h'
    · rw [h']; exact hend π ⟨hp.le, le_rfl⟩ hQπ
    exact (hGd θ ⟨h, h'⟩).continuousAt.continuousWithinAt
  have hgm : Measurable g := hgc.measurable
  have hdm : Measurable (deriv g) := hdc.measurable
  have hG'm : Measurable G' := by rw [hG'def]; fun_prop
  have e1 : ∀ θ ∈ Icc (0 : ℝ) π, |g θ ^ 2 * sin θ| ≤ B ^ 2 := by
    intro θ hθ
    have hgθ := hB' θ hθ
    have hs := hsin_le θ
    rw [abs_mul, abs_pow]
    calc |g θ| ^ 2 * |sin θ| ≤ B ^ 2 * 1 := by gcongr
      _ = B ^ 2 := by ring
  have e2 : ∀ θ ∈ Icc (0 : ℝ) π, |q θ ^ 2 * sin θ ^ 3| ≤ B ^ 2 := by
    intro θ hθ
    have hq := hqb θ hθ
    have hs := hsin_le θ
    rw [abs_mul, abs_pow, abs_pow]
    calc |q θ| ^ 2 * |sin θ| ^ 3 ≤ B ^ 2 * 1 ^ 3 := by gcongr
      _ = B ^ 2 := by ring
  have e3 : ∀ θ ∈ Icc (0 : ℝ) π, |(g θ - 2 * cos θ * q θ) ^ 2 * sin θ| ≤ (B + 2 * B) ^ 2 := by
    intro θ hθ
    have := bound3 (hB' θ hθ) (hqb θ hθ) (hcos_le θ)
    have hs := hsin_le θ
    rw [abs_mul, abs_pow]
    calc |g θ - 2 * cos θ * q θ| ^ 2 * |sin θ| ≤ (B + 2 * B) ^ 2 * 1 := by gcongr
      _ = (B + 2 * B) ^ 2 := by ring
  have hG'b : ∀ θ ∈ Icc 0 π, |G' θ| ≤ B ^ 2 + 2 * B ^ 2 + (B + 2 * B) ^ 2 := by
    intro θ hθ
    have h1 := e1 θ hθ
    have h2 := e2 θ hθ
    have h3 := e3 θ hθ
    rw [hG'def]; dsimp only
    have a1 := abs_sub_le' (g θ ^ 2 * sin θ - 2 * q θ ^ 2 * sin θ ^ 3)
      ((g θ - 2 * cos θ * q θ) ^ 2 * sin θ)
    have a2 := abs_sub_le' (g θ ^ 2 * sin θ) (2 * q θ ^ 2 * sin θ ^ 3)
    have a3 : |2 * q θ ^ 2 * sin θ ^ 3| = 2 * |q θ ^ 2 * sin θ ^ 3| := by
      rw [mul_assoc, abs_mul, abs_two]
    linarith
  have hG'i : IntervalIntegrable G' volume 0 π := hbdd G' hG'm _ hG'b
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hp.le hGcont hGd hG'i
  have hG0 : G 0 = 0 := by simp [hGdef]
  have hGπ : G π = 0 := by simp [hGdef]
  rw [hG0, hGπ, sub_zero] at hftc

  have iA : IntervalIntegrable (fun θ => g θ ^ 2 * sin θ) volume 0 π :=
    (by fun_prop : Continuous fun θ => g θ ^ 2 * sin θ).intervalIntegrable _ _
  have iJ : IntervalIntegrable (fun θ => q θ ^ 2 * sin θ ^ 3) volume 0 π :=
    hbdd _ (by fun_prop) (B ^ 2) e2
  have iD : IntervalIntegrable (fun θ => (g θ - 2 * cos θ * q θ) ^ 2 * sin θ) volume 0 π :=
    hbdd _ (by fun_prop) ((B + 2 * B) ^ 2) e3
  have hDnn : 0 ≤ ∫ θ in (0 : ℝ)..π, (g θ - 2 * cos θ * q θ) ^ 2 * sin θ :=
    intervalIntegral.integral_nonneg hp.le fun θ hθ =>
      mul_nonneg (sq_nonneg _) (sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)
  have hsplitG : ∫ θ in (0 : ℝ)..π, G' θ = (∫ θ in (0 : ℝ)..π, g θ ^ 2 * sin θ) -
      2 * (∫ θ in (0 : ℝ)..π, q θ ^ 2 * sin θ ^ 3) -
        ∫ θ in (0 : ℝ)..π, (g θ - 2 * cos θ * q θ) ^ 2 * sin θ := by
    calc ∫ θ in (0 : ℝ)..π, G' θ
        = ∫ θ in (0 : ℝ)..π, ((g θ ^ 2 * sin θ - 2 * (q θ ^ 2 * sin θ ^ 3)) -
            (g θ - 2 * cos θ * q θ) ^ 2 * sin θ) :=
          intervalIntegral.integral_congr fun θ _ => by rw [hG'def]; dsimp only; ring
      _ = (∫ θ in (0 : ℝ)..π, (g θ ^ 2 * sin θ - 2 * (q θ ^ 2 * sin θ ^ 3))) -
            ∫ θ in (0 : ℝ)..π, (g θ - 2 * cos θ * q θ) ^ 2 * sin θ :=
          intervalIntegral.integral_sub (iA.sub (iJ.const_mul 2)) iD
      _ = _ := by
          rw [intervalIntegral.integral_sub iA (iJ.const_mul 2), intervalIntegral.integral_const_mul]
  have hJ : 2 * (∫ θ in (0 : ℝ)..π, q θ ^ 2 * sin θ ^ 3) ≤ ∫ θ in (0 : ℝ)..π, g θ ^ 2 * sin θ := by
    rw [hsplitG] at hftc; linarith

  have hibp : ∫ θ in (0 : ℝ)..π, g θ ^ 2 * sin θ = -∫ θ in (0 : ℝ)..π, deriv g θ * Qs g θ := by
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt (a := 0) (b := π)
      (u := g) (v := Qs g) (u' := deriv g) (v' := fun θ => g θ * sin θ)
      hgc.continuousOn hQc.continuousOn (fun θ _ => hd θ) (fun θ _ => hasDerivAt_Qs hgc θ)
      (hdc.intervalIntegrable _ _) ((hgc.mul continuous_sin).intervalIntegrable _ _)
    rw [hQπ, hQ0, mul_zero, mul_zero, sub_zero, zero_sub] at h
    rw [← h]
    exact intervalIntegral.integral_congr fun θ _ => by beta_reduce; ring
  have hCq : ∫ θ in (0 : ℝ)..π, deriv g θ * Qs g θ =
      ∫ θ in (0 : ℝ)..π, deriv g θ * q θ * sin θ ^ 2 := by
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    rw [uIcc_of_le hp.le] at hθ
    beta_reduce; rw [hQq θ hθ]; ring

  set A := ∫ θ in (0 : ℝ)..π, deriv g θ ^ 2 * sin θ with hAdef
  set C := ∫ θ in (0 : ℝ)..π, deriv g θ * q θ * sin θ ^ 2 with hCdef
  set J := ∫ θ in (0 : ℝ)..π, q θ ^ 2 * sin θ ^ 3 with hJdef
  set I := ∫ θ in (0 : ℝ)..π, g θ ^ 2 * sin θ with hIdef
  have iAd : IntervalIntegrable (fun θ => deriv g θ ^ 2 * sin θ) volume 0 π :=
    (by fun_prop : Continuous fun θ => deriv g θ ^ 2 * sin θ).intervalIntegrable _ _
  have hdB : ∃ B', ∀ θ ∈ Icc (0 : ℝ) π, |deriv g θ| ≤ B' := by
    obtain ⟨B', hB'⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := π)).exists_bound_of_continuousOn
      hdc.continuousOn
    exact ⟨B', fun θ hθ => by simpa [Real.norm_eq_abs] using hB' θ hθ⟩
  obtain ⟨B', hB'd⟩ := hdB
  have iC : IntervalIntegrable (fun θ => deriv g θ * q θ * sin θ ^ 2) volume 0 π :=
    hbdd _ (by fun_prop) (B' * B) fun θ hθ => by
      rw [abs_mul, abs_mul, abs_pow]
      have h1 := hB'd θ hθ
      have h2 := hqb θ hθ
      have h3 := hsin_le θ
      have h4 : |sin θ| ^ 2 ≤ 1 := by
        have := abs_nonneg (sin θ); nlinarith
      have h5 := abs_nonneg (deriv g θ)
      have h6 := abs_nonneg (q θ)
      have h7 : |deriv g θ| * |q θ| ≤ B' * B := mul_le_mul h1 h2 h6 (le_trans h5 h1)
      have h8 := mul_nonneg h5 h6
      nlinarith
  have hquad : ∀ t : ℝ, 0 ≤ A * (t * t) + 2 * C * t + J := by
    intro t
    have h0 : 0 ≤ ∫ θ in (0 : ℝ)..π, (t * deriv g θ + q θ * sin θ) ^ 2 * sin θ :=
      intervalIntegral.integral_nonneg hp.le fun θ hθ =>
        mul_nonneg (sq_nonneg _) (sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)
    have hexp : ∫ θ in (0 : ℝ)..π, (t * deriv g θ + q θ * sin θ) ^ 2 * sin θ =
        A * (t * t) + 2 * C * t + J := by
      calc ∫ θ in (0 : ℝ)..π, (t * deriv g θ + q θ * sin θ) ^ 2 * sin θ
          = ∫ θ in (0 : ℝ)..π, ((t * t) * (deriv g θ ^ 2 * sin θ) +
              (2 * t) * (deriv g θ * q θ * sin θ ^ 2) + q θ ^ 2 * sin θ ^ 3) :=
            intervalIntegral.integral_congr fun θ _ => by beta_reduce; ring
        _ = (∫ θ in (0 : ℝ)..π, ((t * t) * (deriv g θ ^ 2 * sin θ) +
              (2 * t) * (deriv g θ * q θ * sin θ ^ 2))) + ∫ θ in (0 : ℝ)..π, q θ ^ 2 * sin θ ^ 3 :=
            intervalIntegral.integral_add ((iAd.const_mul _).add (iC.const_mul _)) iJ
        _ = ((∫ θ in (0 : ℝ)..π, (t * t) * (deriv g θ ^ 2 * sin θ)) +
              ∫ θ in (0 : ℝ)..π, (2 * t) * (deriv g θ * q θ * sin θ ^ 2)) +
                ∫ θ in (0 : ℝ)..π, q θ ^ 2 * sin θ ^ 3 := by
            rw [intervalIntegral.integral_add (iAd.const_mul _) (iC.const_mul _)]
        _ = A * (t * t) + 2 * C * t + J := by
            rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]; ring
    linarith
  have hdisc := discrim_le_zero hquad
  unfold discrim at hdisc
  have hA0 : 0 ≤ A := intervalIntegral.integral_nonneg hp.le fun θ hθ =>
    mul_nonneg (sq_nonneg _) (sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)
  have hI0 : 0 ≤ I := intervalIntegral.integral_nonneg hp.le fun θ hθ =>
    mul_nonneg (sq_nonneg _) (sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)
  have hIC : I = -C := by rw [hibp, hCq]
  have hCS : C ^ 2 ≤ A * J := by nlinarith
  have hI2 : I ^ 2 ≤ A * J := by rw [hIC]; nlinarith
  have hJ' : 2 * J ≤ I := hJ
  by_contra hcon
  push_neg at hcon
  have hIpos : 0 < I := by linarith
  have h1 : A * J ≤ A * (I / 2) := mul_le_mul_of_nonneg_left (by linarith) hA0
  have h2 : I ^ 2 ≤ A * (I / 2) := le_trans hI2 h1
  nlinarith

theorem radial_gap_var {w : ℝ → ℝ} {R : ℝ} (hw1 : ContDiff ℝ 1 w) (hR : 0 < R)
    (hconst : ∀ r, R ≤ r → w r = w R) :
    3 / 4 * ((∫ r in Ioi 0, w r ^ 2 * nu r) - 4 * (∫ r in Ioi 0, w r * nu r) ^ 2) ≤
      ∫ r in Ioi 0, deriv w r ^ 2 * nu r := by
  have hw : Continuous w := hw1.continuous
  obtain ⟨B, hB0, hB⟩ := bound_of_const hw hR (fun r hr => by
    rw [hconst r hr.le, hconst (R + 1) (by linarith)])
  have hI : ∀ g : ℝ → ℝ, Continuous g → ∀ C, (∀ r, 0 < r → |g r| ≤ C) →
      IntegrableOn (fun r => g r * nu r) (Ioi 0) := by
    intro g hg C hC
    exact nu_integrableOn.bdd_mul' (c := C) hg.aestronglyMeasurable.restrict
      (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr => by
        rw [Real.norm_eq_abs]; exact hC r hr)
  set m := ∫ r in Ioi 0, w r * nu r with hm
  set c := 4 * m with hc
  have hnu : ∫ r in Ioi 0, nu r = 1 / 4 := by
    rw [integral_nu_Ioi le_rfl, tail]; simp
  have i1 := hI w hw B fun r hr => hB r hr.le
  have i2 := hI (fun r => w r ^ 2) (hw.pow 2) (B ^ 2) fun r hr => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hB r hr.le) 2
  have hconst' : ∀ r, R ≤ r → (fun r => w r - c) r = (fun r => w r - c) R := fun r hr => by
    simp only [hconst r hr]
  have hmean' : ∫ r in Ioi 0, (fun r => w r - c) r * nu r = 0 := by
    calc ∫ r in Ioi 0, (fun r => w r - c) r * nu r
        = ∫ r in Ioi 0, (w r * nu r - c * nu r) :=
          setIntegral_congr_fun measurableSet_Ioi fun r _ => by beta_reduce; ring
      _ = m - c * (1 / 4) := by
          rw [integral_sub i1 (nu_integrableOn.const_mul c), MeasureTheory.integral_const_mul, hnu]
      _ = 0 := by rw [hc]; ring
  have hgap := radial_gap (w := fun r => w r - c) (hw1.sub contDiff_const) hR hconst' hmean'
  have hd : ∀ r, deriv (fun r => w r - c) r = deriv w r := fun r => deriv_sub_const c
  simp only [hd] at hgap
  have j1 : IntegrableOn (fun r => (2 * c) * (w r * nu r)) (Ioi 0) := i1.const_mul _
  have j2 : IntegrableOn (fun r => c ^ 2 * nu r) (Ioi 0) := nu_integrableOn.const_mul _
  have j12 : IntegrableOn (fun r => (2 * c) * (w r * nu r) - c ^ 2 * nu r) (Ioi 0) := j1.sub j2
  have hsq : ∫ r in Ioi 0, (w r - c) ^ 2 * nu r =
      (∫ r in Ioi 0, w r ^ 2 * nu r) - 4 * m ^ 2 := by
    calc ∫ r in Ioi 0, (w r - c) ^ 2 * nu r
        = ∫ r in Ioi 0, (w r ^ 2 * nu r - ((2 * c) * (w r * nu r) - c ^ 2 * nu r)) :=
          setIntegral_congr_fun measurableSet_Ioi fun r _ => by beta_reduce; ring
      _ = (∫ r in Ioi 0, w r ^ 2 * nu r) -
            ((∫ r in Ioi 0, (2 * c) * (w r * nu r)) - ∫ r in Ioi 0, c ^ 2 * nu r) := by
          rw [integral_sub i2 j12, integral_sub j1 j2]
      _ = (∫ r in Ioi 0, w r ^ 2 * nu r) - ((2 * c) * m - c ^ 2 * (1 / 4)) := by
          rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, hnu]
      _ = _ := by rw [hc]; ring
  rw [hsq] at hgap
  exact hgap

end

end RecognitionPhysics.Derivation.Foundation.HydrogenGap1D
