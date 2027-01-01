import Mathlib

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum

open MeasureTheory Set Filter Topology

noncomputable section

theorem scaled_anti (g : ℝ → ℝ) (hg : AntitoneOn g (Ici 0)) (h : ℝ) (hh : 0 < h) (a : ℕ) :
    AntitoneOn (fun t => g (h * t)) (Icc (0 : ℝ) (0 + a)) := by
  intro x hx y hy hxy
  have hx0 : 0 ≤ x := hx.1
  have hy0 : 0 ≤ y := hy.1
  exact hg (show 0 ≤ h * x by positivity) (show 0 ≤ h * y by positivity) (mul_le_mul_of_nonneg_left hxy hh.le)

theorem scaled_integral (g : ℝ → ℝ) (h : ℝ) (hh : 0 < h) (a : ℕ) :
    ∫ x in (0 : ℝ)..(0 + a), g (h * x) = h⁻¹ * ∫ x in (0 : ℝ)..h * a, g x := by
  rw [zero_add, intervalIntegral.integral_comp_mul_left (f := g) hh.ne', mul_zero, smul_eq_mul]

theorem partial_upper (g : ℝ → ℝ) (hg : AntitoneOn g (Ici 0)) (h : ℝ) (hh : 0 < h) (a : ℕ) :
    h * ∑ i ∈ Finset.range a, g (h * ((i + 1 : ℕ) : ℝ)) ≤ ∫ x in (0 : ℝ)..h * a, g x := by
  have hs := (scaled_anti g hg h hh a).sum_le_integral
  rw [scaled_integral g h hh a] at hs
  simp only [zero_add] at hs
  calc h * ∑ i ∈ Finset.range a, g (h * ((i + 1 : ℕ) : ℝ)) ≤ h * (h⁻¹ * ∫ x in (0 : ℝ)..h * a, g x) :=
        mul_le_mul_of_nonneg_left hs hh.le
    _ = ∫ x in (0 : ℝ)..h * a, g x := by field_simp

theorem partial_lower (g : ℝ → ℝ) (hg : AntitoneOn g (Ici 0)) (h : ℝ) (hh : 0 < h) (a : ℕ) :
    ∫ x in (0 : ℝ)..h * a, g x ≤ h * ∑ i ∈ Finset.range a, g (h * (i : ℝ)) := by
  have hs := (scaled_anti g hg h hh a).integral_le_sum
  rw [scaled_integral g h hh a] at hs
  simp only [zero_add] at hs
  calc ∫ x in (0 : ℝ)..h * a, g x = h * (h⁻¹ * ∫ x in (0 : ℝ)..h * a, g x) := by field_simp
    _ ≤ h * ∑ i ∈ Finset.range a, g (h * (i : ℝ)) := mul_le_mul_of_nonneg_left hs hh.le

theorem interval_le_Ioi (g : ℝ → ℝ) (hpos : ∀ x, 0 ≤ x → 0 ≤ g x) (hint : IntegrableOn g (Ioi 0)) (b : ℝ) (hb : 0 ≤ b) :
    ∫ x in (0 : ℝ)..b, g x ≤ ∫ x in Ioi (0 : ℝ), g x := by
  rw [intervalIntegral.integral_of_le hb]
  exact setIntegral_mono_set hint ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall (fun x hx => hpos x (le_of_lt hx))))
    (Eventually.of_forall Ioc_subset_Ioi_self)

theorem half_line_bounds (g : ℝ → ℝ) (hg : AntitoneOn g (Ici 0)) (hpos : ∀ x, 0 ≤ x → 0 ≤ g x)
    (hint : IntegrableOn g (Ioi 0)) (h : ℝ) (hh : 0 < h) :
    Summable (fun i : ℕ => g (h * ((i : ℝ) + 1))) ∧
      h * ∑' i : ℕ, g (h * ((i : ℝ) + 1)) ≤ ∫ x in Ioi (0 : ℝ), g x ∧
      ∫ x in Ioi (0 : ℝ), g x ≤ h * ∑' i : ℕ, g (h * ((i : ℝ) + 1)) + h * g 0 := by
  have hnn : ∀ i : ℕ, 0 ≤ g (h * ((i : ℝ) + 1)) := fun i => hpos _ (by positivity)
  have hpart : ∀ a : ℕ, ∑ i ∈ Finset.range a, g (h * ((i : ℝ) + 1)) ≤ h⁻¹ * ∫ x in Ioi (0 : ℝ), g x := by
    intro a
    have h1 := partial_upper g hg h hh a
    have h2 := interval_le_Ioi g hpos hint (h * a) (by positivity)
    push_cast at h1
    rw [le_inv_mul_iff₀ hh]
    linarith
  have hsum : Summable (fun i : ℕ => g (h * ((i : ℝ) + 1))) := summable_of_sum_range_le hnn hpart
  refine ⟨hsum, ?_, ?_⟩
  · have := Real.tsum_le_of_sum_range_le hnn hpart
    rw [le_inv_mul_iff₀ hh] at this
    exact this
  · have hb : Tendsto (fun a : ℕ => h * ((a : ℝ) + 1)) atTop atTop :=
      Tendsto.const_mul_atTop hh (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    have hlim := intervalIntegral_tendsto_integral_Ioi 0 hint hb
    refine le_of_tendsto' hlim (fun a => ?_)
    have h1 := partial_lower g hg h hh (a + 1)
    rw [Finset.sum_range_succ'] at h1
    have h2 : ∑ i ∈ Finset.range a, g (h * ((i : ℝ) + 1)) ≤ ∑' i : ℕ, g (h * ((i : ℝ) + 1)) :=
      hsum.sum_le_tsum (Finset.range a) (fun i _ => hnn i)
    have h3 := mul_le_mul_of_nonneg_left h2 hh.le
    push_cast at h1
    simp only [mul_zero] at h1
    have h4 : h * (∑ i ∈ Finset.range a, g (h * ((i : ℝ) + 1)) + g 0) =
        h * ∑ i ∈ Finset.range a, g (h * ((i : ℝ) + 1)) + h * g 0 := mul_add _ _ _
    linarith

theorem line_bounds (g : ℝ → ℝ) (hg : AntitoneOn g (Ici 0)) (hpos : ∀ x, 0 ≤ x → 0 ≤ g x)
    (hint : IntegrableOn g (Ioi 0)) (h : ℝ) (hh : 0 < h) :
    Summable (fun m : ℤ => g |h * (m : ℝ)|) ∧
      |h * ∑' m : ℤ, g |h * (m : ℝ)| - 2 * ∫ x in Ioi (0 : ℝ), g x| ≤ h * g 0 := by
  obtain ⟨hs, hu, hl⟩ := half_line_bounds g hg hpos hint h hh
  have p1 : ∀ n : ℕ, g |h * ((((n : ℤ) + 1 : ℤ)) : ℝ)| = g (h * ((n : ℝ) + 1)) := by
    intro n
    push_cast
    rw [abs_of_pos (by positivity)]
  have p2 : ∀ n : ℕ, g |h * (((-((n : ℤ) + 1) : ℤ)) : ℝ)| = g (h * ((n : ℝ) + 1)) := by
    intro n
    push_cast
    rw [show h * -((n : ℝ) + 1) = -(h * ((n : ℝ) + 1)) by ring, abs_neg, abs_of_pos (by positivity)]
  have hs1 : Summable (fun n : ℕ => g |h * ((((n : ℤ) + 1 : ℤ)) : ℝ)|) := hs.congr (fun n => (p1 n).symm)
  have hs2 : Summable (fun n : ℕ => g |h * (((-((n : ℤ) + 1) : ℤ)) : ℝ)|) := hs.congr (fun n => (p2 n).symm)
  refine ⟨Summable.of_add_one_of_neg_add_one (f := fun m : ℤ => g |h * (m : ℝ)|) hs1 hs2, ?_⟩
  have key := tsum_of_add_one_of_neg_add_one (f := fun m : ℤ => g |h * (m : ℝ)|) hs1 hs2
  rw [tsum_congr p1, tsum_congr p2] at key
  simp only [Int.cast_zero, mul_zero, abs_zero] at key
  set A := ∑' i : ℕ, g (h * ((i : ℝ) + 1))
  rw [key, show h * (A + g 0 + A) = 2 * (h * A) + h * g 0 by ring, abs_le]
  constructor <;> linarith

def slice (φ : ℝ → ℝ) (x t : ℝ) : ℝ := φ (Real.sqrt (x ^ 2 + t ^ 2))

def lineInt (φ : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y, φ (Real.sqrt (x ^ 2 + y ^ 2))

theorem slice_anti (φ : ℝ → ℝ) (hφ : AntitoneOn φ (Ici 0)) (x : ℝ) : AntitoneOn (slice φ x) (Ici 0) := by
  intro s hs t ht hst
  have hs0 : (0 : ℝ) ≤ s := hs
  unfold slice
  exact hφ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt (by nlinarith))

theorem slice_integrable (φ : ℝ → ℝ) (hφ : AntitoneOn φ (Ici 0)) (hpos : ∀ x, 0 ≤ x → 0 ≤ φ x)
    (h1 : IntegrableOn φ (Ioi 0)) (x : ℝ) : IntegrableOn (slice φ x) (Ioi 0) := by
  refine Integrable.mono' h1 ((aemeasurable_restrict_of_antitoneOn measurableSet_Ioi
    ((slice_anti φ hφ x).mono Ioi_subset_Ici_self)).aestronglyMeasurable) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall (fun t ht => ?_))
  have ht0 : (0 : ℝ) ≤ t := le_of_lt ht
  unfold slice
  rw [Real.norm_of_nonneg (hpos _ (Real.sqrt_nonneg _))]
  refine hφ ht0 (Real.sqrt_nonneg _) ?_
  calc t = Real.sqrt (t ^ 2) := (Real.sqrt_sq ht0).symm
    _ ≤ Real.sqrt (x ^ 2 + t ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg x])

theorem lineInt_half (φ : ℝ → ℝ) (x : ℝ) : lineInt φ x = 2 * ∫ t in Ioi (0 : ℝ), slice φ x t := by
  rw [← integral_comp_abs (f := slice φ x)]
  unfold lineInt slice
  simp only [sq_abs]

theorem lineInt_anti (φ : ℝ → ℝ) (hφ : AntitoneOn φ (Ici 0)) (hpos : ∀ x, 0 ≤ x → 0 ≤ φ x)
    (h1 : IntegrableOn φ (Ioi 0)) : AntitoneOn (lineInt φ) (Ici 0) := by
  intro x hx x' hx' hxx
  have hx0 : (0 : ℝ) ≤ x := hx
  rw [lineInt_half, lineInt_half]
  refine mul_le_mul_of_nonneg_left (integral_mono (slice_integrable φ hφ hpos h1 x')
    (slice_integrable φ hφ hpos h1 x) (fun t => ?_)) (by norm_num)
  unfold slice
  exact hφ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt (by nlinarith))

theorem lineInt_nonneg (φ : ℝ → ℝ) (hpos : ∀ x, 0 ≤ x → 0 ≤ φ x) (x : ℝ) : 0 ≤ lineInt φ x :=
  integral_nonneg (fun _ => hpos _ (Real.sqrt_nonneg _))

theorem lineInt_abs (φ : ℝ → ℝ) (x : ℝ) : lineInt φ |x| = lineInt φ x := by
  unfold lineInt
  simp only [sq_abs]

theorem lineInt_integrable (φ : ℝ → ℝ) (h2 : Integrable (fun p : ℝ × ℝ => φ (Real.sqrt (p.1 ^ 2 + p.2 ^ 2)))) :
    Integrable (lineInt φ) :=
  h2.integral_prod_left

theorem plane_iterated (φ : ℝ → ℝ) (h2 : Integrable (fun p : ℝ × ℝ => φ (Real.sqrt (p.1 ^ 2 + p.2 ^ 2)))) :
    ∫ p : ℝ × ℝ, φ (Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) = 2 * ∫ x in Ioi (0 : ℝ), lineInt φ x := by
  rw [← integral_comp_abs (f := lineInt φ)]
  simp only [lineInt_abs]
  exact integral_prod _ h2

theorem cross_arith {h D S A J I c : ℝ} (hh : 0 < h) (k1 : |D| ≤ h * S) (k2 : |h * S - 2 * I| ≤ h * c)
    (k3 : |h * A - 2 * J| ≤ h * (2 * I)) : |h * D + h * A - 2 * J| ≤ h * (4 * I + h * c) := by
  rw [abs_le] at k1 k2 k3 ⊢
  have m1 := mul_le_mul_of_nonneg_left k1.2 hh.le
  have m2 := mul_le_mul_of_nonneg_left k1.1 hh.le
  have m4 := mul_le_mul_of_nonneg_left (show h * S ≤ 2 * I + h * c by linarith [k2.2]) hh.le
  constructor <;> nlinarith

theorem plane_bounds (φ : ℝ → ℝ) (hφ : AntitoneOn φ (Ici 0)) (hpos : ∀ x, 0 ≤ x → 0 ≤ φ x)
    (h1 : IntegrableOn φ (Ioi 0)) (h2 : Integrable (fun p : ℝ × ℝ => φ (Real.sqrt (p.1 ^ 2 + p.2 ^ 2))))
    (h : ℝ) (hh : 0 < h) :
    Summable (fun p : ℤ × ℤ => φ (Real.sqrt ((h * (p.1 : ℝ)) ^ 2 + (h * (p.2 : ℝ)) ^ 2))) ∧
      |h ^ 2 * ∑' p : ℤ × ℤ, φ (Real.sqrt ((h * (p.1 : ℝ)) ^ 2 + (h * (p.2 : ℝ)) ^ 2)) -
        ∫ p : ℝ × ℝ, φ (Real.sqrt (p.1 ^ 2 + p.2 ^ 2))| ≤ h * (4 * (∫ x in Ioi (0 : ℝ), φ x) + h * φ 0) := by
  set F : ℤ × ℤ → ℝ := fun p => φ (Real.sqrt ((h * (p.1 : ℝ)) ^ 2 + (h * (p.2 : ℝ)) ^ 2)) with hF
  have inner : ∀ a : ℤ, Summable (fun b : ℤ => F (a, b)) ∧
      |h * ∑' b : ℤ, F (a, b) - lineInt φ (h * a)| ≤ h * φ |h * (a : ℝ)| := by
    intro a
    obtain ⟨hs, hb⟩ := line_bounds (slice φ (h * a)) (slice_anti φ hφ _) (fun t _ => hpos _ (Real.sqrt_nonneg _))
      (slice_integrable φ hφ hpos h1 _) h hh
    have e : ∀ b : ℤ, slice φ (h * a) |h * (b : ℝ)| = F (a, b) := fun b => by
      simp only [slice, hF, sq_abs]
    have e0 : slice φ (h * a) 0 = φ |h * (a : ℝ)| := by
      simp only [slice]
      rw [show (0 : ℝ) ^ 2 = 0 by norm_num, add_zero, Real.sqrt_sq_eq_abs]
    simp only [e] at hs hb
    rw [e0, ← lineInt_half] at hb
    exact ⟨hs, hb⟩
  obtain ⟨hφs, hφb⟩ := line_bounds φ hφ hpos h1 h hh
  have hΨ := lineInt_integrable φ h2
  obtain ⟨hΨs, hΨb⟩ := line_bounds (lineInt φ) (lineInt_anti φ hφ hpos h1) (fun x _ => lineInt_nonneg φ hpos x)
    hΨ.integrableOn h hh
  simp only [lineInt_abs] at hΨs hΨb
  have hFnn : ∀ p, 0 ≤ F p := fun p => hpos _ (Real.sqrt_nonneg _)
  have hrow : ∀ a : ℤ, ∑' b : ℤ, F (a, b) ≤ h⁻¹ * (lineInt φ (h * a) + h * φ |h * (a : ℝ)|) := by
    intro a
    have := (abs_le.1 (inner a).2).2
    rw [le_inv_mul_iff₀ hh]
    linarith
  have hrows : Summable (fun a : ℤ => ∑' b : ℤ, F (a, b)) :=
    Summable.of_nonneg_of_le (fun a => tsum_nonneg (fun b => hFnn _)) hrow
      ((hΨs.add (hφs.mul_left h)).mul_left h⁻¹)
  have hsum : Summable F := (summable_prod_of_nonneg (fun p => hFnn p)).2 ⟨fun a => (inner a).1, hrows⟩
  refine ⟨hsum, ?_⟩
  rw [hsum.tsum_prod' (fun a => (inner a).1), plane_iterated φ h2]
  have hdiff : Summable (fun a : ℤ => h * ∑' b : ℤ, F (a, b) - lineInt φ (h * a)) :=
    (hrows.mul_left h).sub hΨs
  have hbound : |∑' a : ℤ, (h * ∑' b : ℤ, F (a, b) - lineInt φ (h * a))| ≤ ∑' a : ℤ, h * φ |h * (a : ℝ)| := by
    rw [abs_le]
    constructor
    · rw [← tsum_neg]
      exact Summable.tsum_le_tsum (fun a => by linarith [(abs_le.1 (inner a).2).1]) (hφs.mul_left h).neg hdiff
    · exact Summable.tsum_le_tsum (fun a => (abs_le.1 (inner a).2).2) hdiff (hφs.mul_left h)
  have hsplit : h ^ 2 * ∑' a : ℤ, ∑' b : ℤ, F (a, b) =
      h * ∑' a : ℤ, (h * ∑' b : ℤ, F (a, b) - lineInt φ (h * a)) + h * ∑' a : ℤ, lineInt φ (h * a) := by
    rw [(hrows.mul_left h).tsum_sub hΨs, tsum_mul_left]
    ring
  rw [hsplit]
  rw [tsum_mul_left] at hbound
  have hφ0 : lineInt φ 0 = 2 * ∫ x in Ioi (0 : ℝ), φ x := by
    rw [lineInt_half]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    simp only [slice]
    rw [show (0 : ℝ) ^ 2 = 0 by norm_num, zero_add, Real.sqrt_sq (le_of_lt ht)]
  rw [hφ0] at hΨb
  exact cross_arith hh hbound hφb hΨb

theorem plane_limit (φ : ℝ → ℝ) (hφ : AntitoneOn φ (Ici 0)) (hpos : ∀ x, 0 ≤ x → 0 ≤ φ x)
    (h1 : IntegrableOn φ (Ioi 0)) (h2 : Integrable (fun p : ℝ × ℝ => φ (Real.sqrt (p.1 ^ 2 + p.2 ^ 2)))) :
    Tendsto (fun h : ℝ => h ^ 2 * ∑' p : ℤ × ℤ, φ (Real.sqrt ((h * (p.1 : ℝ)) ^ 2 + (h * (p.2 : ℝ)) ^ 2))) (𝓝[>] 0)
      (𝓝 (∫ p : ℝ × ℝ, φ (Real.sqrt (p.1 ^ 2 + p.2 ^ 2)))) := by
  have hb : Tendsto (fun h : ℝ => h * (4 * (∫ x in Ioi (0 : ℝ), φ x) + h * φ 0)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun h : ℝ => h * (4 * (∫ x in Ioi (0 : ℝ), φ x) + h * φ 0)) :=
      continuous_id'.mul (continuous_const.add (continuous_id'.mul continuous_const))
    have := hc.tendsto 0
    simp only [zero_mul] at this
    exact tendsto_nhdsWithin_of_tendsto_nhds this
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall (fun h => norm_nonneg _)) ?_ hb
  filter_upwards [self_mem_nhdsWithin] with h hh
  rw [Real.norm_eq_abs]
  exact (plane_bounds φ hφ hpos h1 h2 h hh).2

theorem disc_two : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) = Real.pi := by
  have hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by rw [finrank_euclideanSpace, Fintype.card_fin]
  rw [measureReal_def, InnerProductSpace.volume_ball, hd]
  push_cast
  rw [show (2 : ℝ) / 2 + 1 = 2 by norm_num, Real.Gamma_two, Real.sq_sqrt Real.pi_pos.le, div_one, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal Real.pi_pos.le]
  ring

def planeEquiv : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

theorem planeEquiv_mp : MeasurePreserving planeEquiv volume volume :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).trans (volume_preserving_finTwoArrow ℝ)

theorem planeEquiv_norm (f : ℝ → ℝ) :
    (fun p : ℝ × ℝ => f (Real.sqrt (p.1 ^ 2 + p.2 ^ 2))) ∘ planeEquiv = fun x => f ‖x‖ := by
  funext x
  simp only [Function.comp_apply, EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  rfl

theorem plane_radial (f : ℝ → ℝ) :
    ∫ p : ℝ × ℝ, f (Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) = 2 * Real.pi * ∫ r in Ioi (0 : ℝ), r * f r := by
  have hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by rw [finrank_euclideanSpace, Fintype.card_fin]
  rw [← planeEquiv_mp.integral_comp' (fun p : ℝ × ℝ => f (Real.sqrt (p.1 ^ 2 + p.2 ^ 2)))]
  have e := congrFun (planeEquiv_norm f)
  simp only [Function.comp_apply] at e
  simp only [e]
  rw [integral_fun_norm_addHaar volume f, hd, disc_two]
  simp only [nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 by norm_num, pow_one]
  ring

theorem plane_radial_integrable (f : ℝ → ℝ) :
    Integrable (fun p : ℝ × ℝ => f (Real.sqrt (p.1 ^ 2 + p.2 ^ 2))) ↔ IntegrableOn (fun r => r * f r) (Ioi 0) := by
  have hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by rw [finrank_euclideanSpace, Fintype.card_fin]
  rw [← planeEquiv_mp.integrable_comp_emb planeEquiv.measurableEmbedding, planeEquiv_norm f,
    integrable_fun_norm_addHaar volume (f := f), hd]
  simp only [show (2 : ℕ) - 1 = 1 by norm_num, pow_one, smul_eq_mul]

def platePhi (ρ d ξ q : ℝ) : ℝ := -Real.log (1 - ρ * Real.exp (-(2 * d * Real.sqrt (ξ ^ 2 + q ^ 2))))

theorem plate_y_le (ρ d ξ q : ℝ) (hρ1 : ρ ≤ 1) (hd : 0 < d) (hξ : ξ ≠ 0) :
    ρ * Real.exp (-(2 * d * Real.sqrt (ξ ^ 2 + q ^ 2))) ≤ Real.exp (-(2 * d * |ξ|)) ∧
      Real.exp (-(2 * d * |ξ|)) < 1 := by
  have hs : |ξ| ≤ Real.sqrt (ξ ^ 2 + q ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg q])
  have he : Real.exp (-(2 * d * Real.sqrt (ξ ^ 2 + q ^ 2))) ≤ Real.exp (-(2 * d * |ξ|)) :=
    Real.exp_le_exp.2 (by nlinarith)
  refine ⟨?_, ?_⟩
  · calc ρ * Real.exp (-(2 * d * Real.sqrt (ξ ^ 2 + q ^ 2))) ≤ 1 * Real.exp (-(2 * d * Real.sqrt (ξ ^ 2 + q ^ 2))) :=
          mul_le_mul_of_nonneg_right hρ1 (Real.exp_pos _).le
      _ ≤ Real.exp (-(2 * d * |ξ|)) := by rw [one_mul]; exact he
  · rw [Real.exp_lt_one_iff]
    have : 0 < |ξ| := abs_pos.2 hξ
    nlinarith

theorem platePhi_nonneg (ρ d ξ q : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hd : 0 < d) (hξ : ξ ≠ 0) : 0 ≤ platePhi ρ d ξ q := by
  obtain ⟨a1, a2⟩ := plate_y_le ρ d ξ q hρ1 hd hξ
  have hy0 : 0 ≤ ρ * Real.exp (-(2 * d * Real.sqrt (ξ ^ 2 + q ^ 2))) := mul_nonneg hρ0 (Real.exp_pos _).le
  unfold platePhi
  rw [neg_nonneg]
  exact Real.log_nonpos (by linarith) (by linarith)

theorem platePhi_anti (ρ d ξ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hd : 0 < d) (hξ : ξ ≠ 0) :
    AntitoneOn (platePhi ρ d ξ) (Ici 0) := by
  intro s hs t ht hst
  have hs0 : (0 : ℝ) ≤ s := hs
  obtain ⟨a1, a2⟩ := plate_y_le ρ d ξ s hρ1 hd hξ
  unfold platePhi
  rw [neg_le_neg_iff]
  have hq : Real.sqrt (ξ ^ 2 + s ^ 2) ≤ Real.sqrt (ξ ^ 2 + t ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
  have he : Real.exp (-(2 * d * Real.sqrt (ξ ^ 2 + t ^ 2))) ≤ Real.exp (-(2 * d * Real.sqrt (ξ ^ 2 + s ^ 2))) :=
    Real.exp_le_exp.2 (by nlinarith)
  exact Real.log_le_log (by linarith) (by nlinarith [mul_le_mul_of_nonneg_left he hρ0])

theorem platePhi_le (ρ d ξ q : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hd : 0 < d) (hξ : ξ ≠ 0) (hq : 0 ≤ q) :
    platePhi ρ d ξ q ≤ Real.exp (-(2 * d) * q) / (1 - Real.exp (-(2 * d * |ξ|))) := by
  obtain ⟨a1, a2⟩ := plate_y_le ρ d ξ q hρ1 hd hξ
  set y := ρ * Real.exp (-(2 * d * Real.sqrt (ξ ^ 2 + q ^ 2))) with hy
  set E := Real.exp (-(2 * d * |ξ|))
  have hy0 : 0 ≤ y := mul_nonneg hρ0 (Real.exp_pos _).le
  have hyq : y ≤ Real.exp (-(2 * d) * q) := by
    have hs : q ≤ Real.sqrt (ξ ^ 2 + q ^ 2) := by
      calc q = Real.sqrt (q ^ 2) := (Real.sqrt_sq hq).symm
        _ ≤ Real.sqrt (ξ ^ 2 + q ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ξ])
    have he : Real.exp (-(2 * d * Real.sqrt (ξ ^ 2 + q ^ 2))) ≤ Real.exp (-(2 * d) * q) := Real.exp_le_exp.2 (by nlinarith)
    calc y ≤ 1 * Real.exp (-(2 * d * Real.sqrt (ξ ^ 2 + q ^ 2))) := mul_le_mul_of_nonneg_right hρ1 (Real.exp_pos _).le
      _ ≤ Real.exp (-(2 * d) * q) := by rw [one_mul]; exact he
  have hlog := Real.one_sub_inv_le_log_of_pos (show 0 < 1 - y by linarith)
  have hc : 0 < 1 - E := by linarith
  have hne : (1 - y) ≠ 0 := (show (0 : ℝ) < 1 - y by linarith).ne'
  have h1 : (1 - y)⁻¹ - 1 = y / (1 - y) := by field_simp; ring
  have h2 : y / (1 - y) ≤ Real.exp (-(2 * d) * q) / (1 - E) := by
    rw [div_le_div_iff₀ (by linarith) hc]
    nlinarith [mul_le_mul_of_nonneg_left (show 1 - E ≤ 1 - y by linarith) hy0,
      mul_le_mul_of_nonneg_right hyq (show 0 ≤ 1 - y by linarith)]
  unfold platePhi
  linarith

theorem platePhi_continuous (ρ d ξ : ℝ) (hρ1 : ρ ≤ 1) (hd : 0 < d) (hξ : ξ ≠ 0) :
    Continuous (platePhi ρ d ξ) := by
  unfold platePhi
  refine Continuous.neg (Continuous.log (by fun_prop) (fun q => ?_))
  obtain ⟨a1, a2⟩ := plate_y_le ρ d ξ q hρ1 hd hξ
  exact ne_of_gt (by linarith)

theorem platePhi_integrable (ρ d ξ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hd : 0 < d) (hξ : ξ ≠ 0) :
    IntegrableOn (platePhi ρ d ξ) (Ioi 0) := by
  refine Integrable.mono' ((exp_neg_integrableOn_Ioi 0 (show 0 < 2 * d by linarith)).div_const
    (1 - Real.exp (-(2 * d * |ξ|))))
    (platePhi_continuous ρ d ξ hρ1 hd hξ).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall (fun q hq => ?_))
  rw [Real.norm_of_nonneg (platePhi_nonneg ρ d ξ q hρ0 hρ1 hd hξ)]
  exact platePhi_le ρ d ξ q hρ0 hρ1 hd hξ (le_of_lt hq)

theorem platePhi_r_integrable (ρ d ξ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hd : 0 < d) (hξ : ξ ≠ 0) :
    IntegrableOn (fun r => r * platePhi ρ d ξ r) (Ioi 0) := by
  have hc : 0 < 1 - Real.exp (-(2 * d * |ξ|)) := by
    have := (plate_y_le ρ d ξ 0 hρ1 hd hξ).2
    linarith
  refine Integrable.mono' ((exp_neg_integrableOn_Ioi 0 hd).div_const (d * (1 - Real.exp (-(2 * d * |ξ|)))))
    (continuous_id.mul (platePhi_continuous ρ d ξ hρ1 hd hξ)).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall (fun r hr => ?_))
  have hr0 : (0 : ℝ) < r := hr
  rw [Real.norm_of_nonneg (mul_nonneg hr0.le (platePhi_nonneg ρ d ξ r hρ0 hρ1 hd hξ))]
  have hb := mul_le_mul_of_nonneg_left (platePhi_le ρ d ξ r hρ0 hρ1 hd hξ hr0.le) hr0.le
  have e1 : 0 < Real.exp (-d * r) := Real.exp_pos _
  have e2 : Real.exp (-(2 * d) * r) = Real.exp (-d * r) * Real.exp (-d * r) := by rw [← Real.exp_add]; ring_nf
  have e3 : Real.exp (-d * r) * Real.exp (d * r) = 1 := by rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have k := Real.add_one_le_exp (d * r)
  have k1 : d * r * Real.exp (-d * r) ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right k e1.le]
  have k2 : r * Real.exp (-(2 * d) * r) ≤ Real.exp (-d * r) / d := by
    rw [e2, le_div_iff₀ hd]
    nlinarith [mul_le_mul_of_nonneg_right k1 e1.le]
  calc r * platePhi ρ d ξ r ≤ r * (Real.exp (-(2 * d) * r) / (1 - Real.exp (-(2 * d * |ξ|)))) := hb
    _ = r * Real.exp (-(2 * d) * r) / (1 - Real.exp (-(2 * d * |ξ|))) := by ring
    _ ≤ Real.exp (-d * r) / d / (1 - Real.exp (-(2 * d * |ξ|))) := div_le_div_of_nonneg_right k2 hc.le
    _ = Real.exp (-d * r) / (d * (1 - Real.exp (-(2 * d * |ξ|)))) := by rw [div_div]

theorem plates_cross_modes (ρ d ξ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hd : 0 < d) (hξ : ξ ≠ 0) :
    Tendsto (fun h : ℝ => h ^ 2 * ∑' p : ℤ × ℤ, platePhi ρ d ξ (Real.sqrt ((h * (p.1 : ℝ)) ^ 2 + (h * (p.2 : ℝ)) ^ 2)))
      (𝓝[>] 0) (𝓝 (∫ k : ℝ × ℝ, platePhi ρ d ξ (Real.sqrt (k.1 ^ 2 + k.2 ^ 2)))) :=
  plane_limit _ (platePhi_anti ρ d ξ hρ0 hρ1 hd hξ) (fun q _ => platePhi_nonneg ρ d ξ q hρ0 hρ1 hd hξ)
    (platePhi_integrable ρ d ξ hρ0 hρ1 hd hξ) ((plane_radial_integrable _).2 (platePhi_r_integrable ρ d ξ hρ0 hρ1 hd hξ))

theorem plate_log_eq (ρ d ξ x y : ℝ) :
    1 / 2 * Real.log (1 - ρ * Real.exp (-(2 * d * Real.sqrt (ξ ^ 2 + x ^ 2 + y ^ 2)))) =
      -(1 / 2) * platePhi ρ d ξ (Real.sqrt (x ^ 2 + y ^ 2)) := by
  unfold platePhi
  rw [Real.sq_sqrt (by positivity), ← add_assoc]
  ring

theorem plates_two_polarizations (ρ : Fin 2 → ℝ) (d ξ : ℝ) (hρ0 : ∀ σ, 0 ≤ ρ σ) (hρ1 : ∀ σ, ρ σ ≤ 1) (hd : 0 < d)
    (hξ : ξ ≠ 0) :
    Tendsto (fun L : ℝ => 1 / L ^ 2 * ∑ σ : Fin 2, ∑' p : ℤ × ℤ, 1 / 2 * Real.log (1 - ρ σ *
        Real.exp (-(2 * d * Real.sqrt (ξ ^ 2 + (2 * Real.pi * p.1 / L) ^ 2 + (2 * Real.pi * p.2 / L) ^ 2)))))
      atTop (𝓝 (∑ σ : Fin 2, 1 / (4 * Real.pi ^ 2) * ∫ k : ℝ × ℝ, 1 / 2 * Real.log (1 - ρ σ *
        Real.exp (-(2 * d * Real.sqrt (ξ ^ 2 + k.1 ^ 2 + k.2 ^ 2)))))) := by
  have hL : Tendsto (fun L : ℝ => 2 * Real.pi / L) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds.div_atTop tendsto_id, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with L hL
    exact div_pos (by positivity) hL
  have hσ : ∀ σ ∈ (Finset.univ : Finset (Fin 2)), Tendsto (fun L : ℝ => 1 / (4 * Real.pi ^ 2) * (-(1 / 2)) *
      ((2 * Real.pi / L) ^ 2 * ∑' p : ℤ × ℤ, platePhi (ρ σ) d ξ
        (Real.sqrt ((2 * Real.pi / L * (p.1 : ℝ)) ^ 2 + (2 * Real.pi / L * (p.2 : ℝ)) ^ 2)))) atTop
      (𝓝 (1 / (4 * Real.pi ^ 2) * (-(1 / 2)) * ∫ k : ℝ × ℝ, platePhi (ρ σ) d ξ (Real.sqrt (k.1 ^ 2 + k.2 ^ 2)))) :=
    fun σ _ => ((plates_cross_modes (ρ σ) d ξ (hρ0 σ) (hρ1 σ) hd hξ).comp hL).const_mul _
  have hsum := tendsto_finset_sum _ hσ
  have hval : ∑ σ : Fin 2, 1 / (4 * Real.pi ^ 2) * ∫ k : ℝ × ℝ, 1 / 2 * Real.log (1 - ρ σ *
        Real.exp (-(2 * d * Real.sqrt (ξ ^ 2 + k.1 ^ 2 + k.2 ^ 2)))) =
      ∑ σ : Fin 2, 1 / (4 * Real.pi ^ 2) * (-(1 / 2)) * ∫ k : ℝ × ℝ, platePhi (ρ σ) d ξ (Real.sqrt (k.1 ^ 2 + k.2 ^ 2)) := by
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    simp only [plate_log_eq]
    rw [integral_const_mul]
    ring
  rw [hval]
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  have e : ∀ p : ℤ × ℤ, 1 / 2 * Real.log (1 - ρ σ *
      Real.exp (-(2 * d * Real.sqrt (ξ ^ 2 + (2 * Real.pi * p.1 / L) ^ 2 + (2 * Real.pi * p.2 / L) ^ 2)))) =
      -(1 / 2) * platePhi (ρ σ) d ξ (Real.sqrt ((2 * Real.pi / L * (p.1 : ℝ)) ^ 2 + (2 * Real.pi / L * (p.2 : ℝ)) ^ 2)) := by
    intro p
    rw [show 2 * Real.pi * (p.1 : ℝ) / L = 2 * Real.pi / L * (p.1 : ℝ) by ring,
      show 2 * Real.pi * (p.2 : ℝ) / L = 2 * Real.pi / L * (p.2 : ℝ) by ring]
    exact plate_log_eq _ _ _ _ _
  simp only [e, tsum_mul_left]
  field_simp
  ring

end

end RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum
