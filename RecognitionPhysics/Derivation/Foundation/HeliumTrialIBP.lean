import RecognitionPhysics.Derivation.Foundation.HeliumHamPoly

namespace RecognitionPhysics.Derivation.Foundation.HeliumTrialIBP

open MeasureTheory Set Real Metric AtomicForms HylleraasPolyList HPoly HylleraasTrial
  HylleraasSix HylleraasEnergy HeliumHamPoly

noncomputable section

def absT (p : HPoly) : HPoly := p.map fun m => ⟨|m.q|, m.A, 0, m.B + m.C⟩

theorem eval_absT_nonneg (p : HPoly) {s t u : ℝ} (hs : 0 ≤ s) (hu : 0 ≤ u) :
    0 ≤ eval (absT p) s t u := by
  induction p with
  | nil => simp [absT]
  | cons m p ih =>
    simp only [absT, List.map_cons, eval_cons] at ih ⊢
    refine add_nonneg ?_ ih
    simp only [evalM, Rat.cast_abs]
    positivity

theorem abs_eval_le (p : HPoly) {s t u : ℝ} (hs : 0 ≤ s) (ht : |t| ≤ u) :
    |eval p s t u| ≤ eval (absT p) s t u := by
  have hu : 0 ≤ u := (abs_nonneg t).trans ht
  induction p with
  | nil => simp [absT]
  | cons m p ih =>
    simp only [absT, List.map_cons, eval_cons] at ih ⊢
    refine (abs_add_le _ _).trans (add_le_add ?_ ih)
    have e1 : |evalM m s t u| = |(m.q : ℝ)| * (s ^ m.A * |t| ^ m.B * u ^ m.C) := by
      simp only [evalM]
      rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, abs_pow, abs_of_nonneg hs,
        abs_of_nonneg hu]
    have e2 : evalM ⟨|m.q|, m.A, 0, m.B + m.C⟩ s t u =
        |(m.q : ℝ)| * (s ^ m.A * u ^ m.B * u ^ m.C) := by
      simp only [evalM, Rat.cast_abs, pow_zero, pow_add]
      ring
    rw [e1, e2]
    gcongr

def Gf (X : HPoly) (ζ : ℚ) (a b c : ℝ) : ℝ := Ef ζ a b * ev X a b c / (a * b * c)

theorem measurable_Ef (ζ : ℚ) : Measurable fun p : ℝ × ℝ × ℝ => Ef ζ p.1 p.2.1 := by
  unfold Ef; fun_prop

theorem measurable_ev (X : HPoly) : Measurable fun p : ℝ × ℝ × ℝ => ev X p.1 p.2.1 p.2.2 := by
  show Measurable fun p : ℝ × ℝ × ℝ => eval X (p.1 + p.2.1) (p.1 - p.2.1) p.2.2
  exact (continuous_eval X (f := fun p : ℝ × ℝ × ℝ => p.1 + p.2.1)
    (g := fun p : ℝ × ℝ × ℝ => p.1 - p.2.1) (h := fun p : ℝ × ℝ × ℝ => p.2.2)
    (by fun_prop) (by fun_prop) (by fun_prop)).measurable

theorem measurable_Gf (X : HPoly) (ζ : ℚ) :
    Measurable fun p : ℝ × ℝ × ℝ => Gf X ζ p.1 p.2.1 p.2.2 :=
  ((measurable_Ef ζ).mul (measurable_ev X)).div (by fun_prop)

theorem measurable_Gf_z (X : HPoly) (ζ : ℚ) :
    Measurable fun z : Space 6 => Gf X ζ (r1 z) (r2 z) (r12 z) :=
  (measurable_Gf X ζ).comp (f := fun z : Space 6 => (r1 z, r2 z, r12 z)) continuous_R.measurable

theorem abs_r1_sub_r2_le (z : Space 6) : |r1 z - r2 z| ≤ r12 z := by
  rw [r1_eq, r2_eq, r12_eq]
  exact abs_norm_sub_norm_le _ _

theorem integrable_Gf (X : HPoly) {ζ : ℚ} (hζ : 0 < ζ) :
    Integrable fun z : Space 6 => Gf X ζ (r1 z) (r2 z) (r12 z) := by
  have hζ2 : (0 : ℚ) < ζ / 2 := by positivity
  have hdom := integrable_poly (ζ / 2) (fun a b c => Gf (absT X) ζ a b c) (absT X) hζ2
    (measurable_Gf (absT X) ζ)
    (fun a b c ha hb hc => by
      have habc : a * b * c ≠ 0 := by positivity
      have e : (((ζ / 2 : ℚ)) : ℝ) = (ζ : ℝ) / 2 := by push_cast; ring
      simp only [Gf, Ef, ev]
      rw [e]
      field_simp)
    (fun a b c ha hb hc _ => by
      have hc0 : 0 < c := lt_of_le_of_lt (abs_nonneg _) hc
      exact div_nonneg (mul_nonneg (exp_pos _).le
        (eval_absT_nonneg _ (by linarith) hc0.le)) (by positivity))
    (fun z => div_nonneg (mul_nonneg (exp_pos _).le
      (eval_absT_nonneg _ (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        (Real.sqrt_nonneg _))) (by unfold r1 r2 r12; positivity))
  refine hdom.mono' (measurable_Gf_z X ζ).aestronglyMeasurable (ae_of_all _ fun z => ?_)
  have hd : 0 ≤ r1 z * r2 z * r12 z := by unfold r1 r2 r12; positivity
  have hs : 0 ≤ r1 z + r2 z := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hE : 0 < Ef ζ (r1 z) (r2 z) := exp_pos _
  simp only [Gf, ev, Real.norm_eq_abs]
  rw [abs_div, abs_mul, abs_of_pos hE, abs_of_nonneg hd]
  gcongr
  exact abs_eval_le X hs (abs_r1_sub_r2_le z)

variable (P : HPoly) (ζ : ℚ)

theorem HPhi_eq : HPhi P ζ = fun z => Gf (hamPoly P ζ) ζ (r1 z) (r2 z) (r12 z) := rfl

theorem integrable_HPhi (hζ : 0 < ζ) : Integrable (HPhi P ζ) := by
  rw [HPhi_eq]
  exact integrable_Gf (hamPoly P ζ) hζ

theorem eval_potPoly (s t u : ℝ) : eval potPoly s t u = -2 * s * u + s ^ 2 / 4 - t ^ 2 / 4 := by
  simp only [potPoly, eval, evalM, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem VcPhi_ae : (fun z => Vc z * Phi P ζ z) =ᵐ[volume]
    fun z => Gf (mul potPoly P) ζ (r1 z) (r2 z) (r12 z) := by
  filter_upwards [ae_pos] with z hz
  obtain ⟨h1, h2, h3⟩ := hz
  simp only [Vc, Phi, psi_apply, Gf, ev, eval_mul, eval_potPoly]
  field_simp
  ring

theorem integrable_VcPhi (hζ : 0 < ζ) : Integrable fun z => Vc z * Phi P ζ z :=
  (integrable_Gf (mul potPoly P) hζ).congr (VcPhi_ae P ζ).symm

variable {C : NNReal} {φ : Space 6 → ℝ}

theorem test_bounded (hφ : LipschitzWith C φ) (hφs : HasCompactSupport φ) :
    ∃ M, 0 ≤ M ∧ ∀ z, |φ z| ≤ M := by
  obtain ⟨M, hM⟩ := hφ.continuous.bounded_above_of_compact_support hφs
  exact ⟨max M 0, le_max_right _ _, fun z => (by simpa [Real.norm_eq_abs] using hM z :
    |φ z| ≤ M).trans (le_max_left _ _)⟩

theorem test_support (hφs : HasCompactSupport φ) :
    ∃ R, 0 ≤ R ∧ tsupport φ ⊆ closedBall (0 : Space 6) R := by
  obtain ⟨R, hR⟩ := hφs.isCompact.isBounded.subset_closedBall (0 : Space 6)
  exact ⟨max R 0, le_max_right _ _, hR.trans (closedBall_subset_closedBall (le_max_left _ _))⟩

theorem integrable_HPhi_mul (hζ : 0 < ζ) (hφ : LipschitzWith C φ) (hφs : HasCompactSupport φ) :
    Integrable fun z => HPhi P ζ z * φ z := by
  obtain ⟨M, _, hM⟩ := test_bounded hφ hφs
  exact (integrable_HPhi P ζ hζ).mul_bdd hφ.continuous.aestronglyMeasurable
    (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hM z)

theorem integrable_VcPhi_mul (hζ : 0 < ζ) (hφ : LipschitzWith C φ) (hφs : HasCompactSupport φ) :
    Integrable fun z => Vc z * Phi P ζ z * φ z := by
  obtain ⟨M, _, hM⟩ := test_bounded hφ hφs
  exact (integrable_VcPhi P ζ hζ).mul_bdd hφ.continuous.aestronglyMeasurable
    (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hM z)

abbrev ax (i : Fin 6) : Space 6 := EuclideanSpace.single i 1

theorem norm_ax (i : Fin 6) : ‖ax i‖ = 1 := by
  rw [ax, EuclideanSpace.norm_single, norm_one]

theorem fderiv_zero_off {F : Space 6 → ℝ} {z : Space 6} (hz : z ∉ tsupport F) :
    fderiv ℝ F z = 0 := by
  have hnhds : F =ᶠ[nhds z] fun _ => (0 : ℝ) := by
    filter_upwards [(isClosed_tsupport F).isOpen_compl.mem_nhds hz] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  rw [hnhds.fderiv_eq]
  exact fderiv_const_apply 0

theorem integrable_grad_axis (hφ : LipschitzWith C φ) (hφs : HasCompactSupport φ) (i : Fin 6) :
    Integrable fun z => fderiv ℝ (Phi P ζ) z (ax i) * fderiv ℝ φ z (ax i) := by
  obtain ⟨R, hR0, hR⟩ := test_support hφs
  obtain ⟨L, hL⟩ := lipschitzOn_Phi P ζ (R + 1)
  have hK : IsCompact (tsupport φ) := hφs
  have hind : Integrable ((tsupport φ).indicator fun _ => (L : ℝ) * C) :=
    (integrableOn_const hK.measure_lt_top.ne).integrable_indicator
      (isClosed_tsupport φ).measurableSet
  refine hind.mono' ((measurable_fderiv_apply_const ℝ _ _).mul
    (measurable_fderiv_apply_const ℝ _ _)).aestronglyMeasurable (ae_of_all _ fun z => ?_)
  by_cases hz : z ∈ tsupport φ
  · rw [Set.indicator_of_mem hz, Real.norm_eq_abs, abs_mul]
    have hzR : z ∈ ball (0 : Space 6) (R + 1) := by
      have := hR hz
      rw [mem_closedBall, dist_zero_right] at this
      rw [mem_ball, dist_zero_right]; linarith
    have hn : closedBall (0 : Space 6) (R + 1) ∈ nhds z :=
      Filter.mem_of_superset (isOpen_ball.mem_nhds hzR) ball_subset_closedBall
    have h1 : |fderiv ℝ (Phi P ζ) z (ax i)| ≤ L := by
      have := (fderiv ℝ (Phi P ζ) z).le_opNorm (ax i)
      rw [norm_ax, mul_one, Real.norm_eq_abs] at this
      exact this.trans (norm_fderiv_le_of_lipschitzOn ℝ hn hL)
    have h2 : |fderiv ℝ φ z (ax i)| ≤ C := by
      have := (fderiv ℝ φ z).le_opNorm (ax i)
      rw [norm_ax, mul_one, Real.norm_eq_abs] at this
      exact this.trans (norm_fderiv_le_of_lipschitz ℝ hφ)
    exact mul_le_mul h1 h2 (abs_nonneg _) L.coe_nonneg
  · rw [Set.indicator_of_notMem hz, fderiv_zero_off hz]
    simp

theorem integrable_grad (hφ : LipschitzWith C φ) (hφs : HasCompactSupport φ) :
    Integrable fun z => ∑ i : Fin 6,
      fderiv ℝ (Phi P ζ) z (EuclideanSpace.single i 1) * fderiv ℝ φ z (EuclideanSpace.single i 1) :=
  integrable_finset_sum _ fun i _ => integrable_grad_axis P ζ hφ hφs i

def lineEquiv (i : Fin 6) : (Fin 5 → ℝ) × ℝ ≃ᵐ Space 6 :=
  MeasurableEquiv.prodComm.trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 6 => ℝ) i).symm.trans
      (MeasurableEquiv.toLp 2 (Fin 6 → ℝ)))

theorem lineEquiv_apply (i : Fin 6) (y : Fin 5 → ℝ) (x : ℝ) :
    lineEquiv i (y, x) = WithLp.toLp 2 (Fin.insertNth i x y) := rfl

theorem lineEquiv_mp (i : Fin 6) : MeasurePreserving (lineEquiv i) volume volume := by
  have h1 : MeasurePreserving (MeasurableEquiv.prodComm : (Fin 5 → ℝ) × ℝ ≃ᵐ ℝ × (Fin 5 → ℝ))
      volume volume := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
    exact Measure.measurePreserving_swap
  have h2 := MeasurePreserving.symm _ (volume_preserving_piFinSuccAbove (fun _ : Fin 6 => ℝ) i)
  have h3 := PiLp.volume_preserving_toLp (Fin 6)
  exact h3.comp (h2.comp h1)

theorem lineEquiv_add (i : Fin 6) (y : Fin 5 → ℝ) (x : ℝ) :
    lineEquiv i (y, x) = lineEquiv i (y, 0) + x • ax i := by
  ext k
  rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨j, rfl⟩
  · simp [lineEquiv_apply, EuclideanSpace.single_apply]
  · simp [lineEquiv_apply, EuclideanSpace.single_apply, Fin.succAbove_ne]

theorem lineEquiv_coord (i : Fin 6) (y : Fin 5 → ℝ) (x : ℝ) {k : Fin 6} (hk : k ≠ i) :
    lineEquiv i (y, x) k = lineEquiv i (y, 0) k := by
  rw [lineEquiv_add i y x]
  simp [EuclideanSpace.single_apply, hk]

theorem ae_transverse (i : Fin 6) (f : Space 6 →L[ℝ] ℝ) (hf : f ≠ 0) (hfi : f (ax i) = 0) :
    ∀ᵐ y : Fin 5 → ℝ, f (lineEquiv i (y, 0)) ≠ 0 := by
  set N := {y : Fin 5 → ℝ | f (lineEquiv i (y, 0)) = 0} with hN
  have hpre : (lineEquiv i) ⁻¹' {w | f w = 0} = N ×ˢ (univ : Set ℝ) := by
    ext ⟨y, x⟩
    simp only [hN, mem_preimage, mem_setOf_eq, mem_prod, mem_univ, and_true]
    rw [lineEquiv_add i y x, map_add, map_smul, hfi, smul_zero, add_zero]
  have h0 : volume (N ×ˢ (univ : Set ℝ)) = 0 := by
    rw [← hpre, (lineEquiv_mp i).measure_preimage_equiv]
    exact null_of_functional f hf
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_univ] at h0
  have hN0 : volume N = 0 := (mul_eq_zero.mp h0).resolve_right ENNReal.top_ne_zero
  rw [ae_iff]
  simpa [hN] using hN0

def c1 (i : Fin 6) : Fin 6 := if i = 0 then 1 else 0

def c2 (i : Fin 6) : Fin 6 := if i = 3 then 4 else 3

def c3 (i : Fin 6) : Fin 6 := if i = 0 ∨ i = 3 then 1 else 0
def c4 (i : Fin 6) : Fin 6 := if i = 0 ∨ i = 3 then 4 else 3

theorem c1_ne (i : Fin 6) : c1 i ≠ i := by fin_cases i <;> decide
theorem c2_ne (i : Fin 6) : c2 i ≠ i := by fin_cases i <;> decide
theorem c3_ne (i : Fin 6) : c3 i ≠ i := by fin_cases i <;> decide
theorem c4_ne (i : Fin 6) : c4 i ≠ i := by fin_cases i <;> decide
theorem c34_ne (i : Fin 6) : c3 i ≠ c4 i := by fin_cases i <;> decide
theorem c1_cases (i : Fin 6) : c1 i = 0 ∨ c1 i = 1 := by fin_cases i <;> decide
theorem c2_cases (i : Fin 6) : c2 i = 3 ∨ c2 i = 4 := by fin_cases i <;> decide
theorem c34_cases (i : Fin 6) : (c3 i = 0 ∧ c4 i = 3) ∨ (c3 i = 1 ∧ c4 i = 4) := by
  fin_cases i <;> decide

theorem coords_of_r1 {w : Space 6} (h : ¬ 0 < r1 w) : w 0 = 0 ∧ w 1 = 0 ∧ w 2 = 0 := by
  have h0 : r1 w = 0 := le_antisymm (not_lt.mp h) (Real.sqrt_nonneg _)
  have hs : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 = 0 := by
    have hn : 0 ≤ w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 := by positivity
    rw [r1, Real.sqrt_eq_zero hn] at h0; exact h0
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]

theorem coords_of_r2 {w : Space 6} (h : ¬ 0 < r2 w) : w 3 = 0 ∧ w 4 = 0 ∧ w 5 = 0 := by
  have h0 : r2 w = 0 := le_antisymm (not_lt.mp h) (Real.sqrt_nonneg _)
  have hs : w 3 ^ 2 + w 4 ^ 2 + w 5 ^ 2 = 0 := by
    have hn : 0 ≤ w 3 ^ 2 + w 4 ^ 2 + w 5 ^ 2 := by positivity
    rw [r2, Real.sqrt_eq_zero hn] at h0; exact h0
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (w 3), sq_nonneg (w 4), sq_nonneg (w 5)]

theorem coords_of_r12 {w : Space 6} (h : ¬ 0 < r12 w) :
    w 0 - w 3 = 0 ∧ w 1 - w 4 = 0 ∧ w 2 - w 5 = 0 := by
  have h0 : r12 w = 0 := le_antisymm (not_lt.mp h) (Real.sqrt_nonneg _)
  have hs : (w 0 - w 3) ^ 2 + (w 1 - w 4) ^ 2 + (w 2 - w 5) ^ 2 = 0 := by
    have hn : 0 ≤ (w 0 - w 3) ^ 2 + (w 1 - w 4) ^ 2 + (w 2 - w 5) ^ 2 := by positivity
    rw [r12, Real.sqrt_eq_zero hn] at h0; exact h0
  refine ⟨?_, ?_, ?_⟩ <;>
    nlinarith [sq_nonneg (w 0 - w 3), sq_nonneg (w 1 - w 4), sq_nonneg (w 2 - w 5)]

theorem proj_ax (i k : Fin 6) (hk : k ≠ i) :
    (EuclideanSpace.proj k : Space 6 →L[ℝ] ℝ) (ax i) = 0 := by
  show (EuclideanSpace.single i (1 : ℝ) : Space 6) k = 0
  rw [EuclideanSpace.single_apply, if_neg hk]

theorem ae_line_off (i : Fin 6) : ∀ᵐ y : Fin 5 → ℝ, ∀ x : ℝ,
    0 < r1 (lineEquiv i (y, x)) ∧ 0 < r2 (lineEquiv i (y, x)) ∧ 0 < r12 (lineEquiv i (y, x)) := by
  have hf3 : ((EuclideanSpace.proj (c3 i) - EuclideanSpace.proj (c4 i) :
      Space 6 →L[ℝ] ℝ)) (ax i) = 0 := by
    rw [ContinuousLinearMap.sub_apply, proj_ax i _ (c3_ne i), proj_ax i _ (c4_ne i), sub_zero]
  filter_upwards [ae_transverse i _ (proj_ne_zero (c1 i)) (proj_ax i _ (c1_ne i)),
    ae_transverse i _ (proj_ne_zero (c2 i)) (proj_ax i _ (c2_ne i)),
    ae_transverse i _ (projDiff_ne_zero (c3 i) (c4 i) (c34_ne i)) hf3] with y hy1 hy2 hy3 x
  have g1 : lineEquiv i (y, 0) (c1 i) ≠ 0 := hy1
  have g2 : lineEquiv i (y, 0) (c2 i) ≠ 0 := hy2
  have g3 : lineEquiv i (y, 0) (c3 i) - lineEquiv i (y, 0) (c4 i) ≠ 0 := hy3
  rw [← lineEquiv_coord i y x (c1_ne i)] at g1
  rw [← lineEquiv_coord i y x (c2_ne i)] at g2
  rw [← lineEquiv_coord i y x (c3_ne i), ← lineEquiv_coord i y x (c4_ne i)] at g3
  refine ⟨?_, ?_, ?_⟩
  · by_contra h
    obtain ⟨e0, e1, e2⟩ := coords_of_r1 h
    rcases c1_cases i with hc | hc <;> rw [hc] at g1 <;> contradiction
  · by_contra h
    obtain ⟨e3, e4, e5⟩ := coords_of_r2 h
    rcases c2_cases i with hc | hc <;> rw [hc] at g2 <;> contradiction
  · by_contra h
    obtain ⟨e0, e1, e2⟩ := coords_of_r12 h
    rcases c34_cases i with ⟨hc, hd⟩ | ⟨hc, hd⟩ <;> rw [hc, hd] at g3 <;> contradiction

theorem lineDeriv_one (F : ℝ → ℝ) (x : ℝ) : lineDeriv ℝ F x 1 = deriv F x := by
  show deriv (fun t : ℝ => F (x + t • (1 : ℝ))) 0 = deriv F x
  simp only [smul_eq_mul, mul_one]
  rw [deriv_comp_const_add, add_zero]

theorem ibp_line {g u : ℝ → ℝ} (hg : ContDiff ℝ 2 g) {D : NNReal} (hu : LipschitzWith D u)
    (hus : HasCompactSupport u) :
    ∫ x, deriv g x * deriv u x = -∫ x, deriv (deriv g) x * u x := by
  obtain ⟨R, hR⟩ := hus.isCompact.isBounded.subset_ball (0 : ℝ)
  have hR1 : 0 < max R 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hsub : tsupport u ⊆ ball (0 : ℝ) (max R 1) :=
    hR.trans (ball_subset_ball (le_max_left _ _))
  let χ : ContDiffBump (0 : ℝ) := ⟨max R 1, max R 1 + 1, hR1, by linarith⟩
  let f : ℝ → ℝ := fun x => χ x * deriv g x
  have hdg : ContDiff ℝ 1 (deriv g) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp (by simpa [one_add_one_eq_two] using hg)).2.2
  have hf_smooth : ContDiff ℝ 1 f := (χ.contDiff (n := 1)).mul hdg
  have hf_supp : HasCompactSupport f := χ.hasCompactSupport.mul_right
  obtain ⟨Cf, hCf⟩ := hf_smooth.lipschitzWith_of_hasCompactSupport hf_supp one_ne_zero
  have hibp := hCf.integral_lineDeriv_mul_eq (μ := volume) hu hus (1 : ℝ)
  have hfg : ∀ x ∈ tsupport u, f =ᶠ[nhds x] deriv g := by
    intro x hx
    filter_upwards [isOpen_ball.mem_nhds (hsub hx)] with y hy
    have : χ y = 1 := χ.one_of_mem_closedBall (ball_subset_closedBall hy)
    simp [f, this]
  have hdu0 : ∀ x ∉ tsupport u, deriv u x = 0 := by
    intro x hx
    have : u =ᶠ[nhds x] fun _ => (0 : ℝ) := by
      filter_upwards [(isClosed_tsupport u).isOpen_compl.mem_nhds hx] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    rw [this.deriv_eq]
    exact deriv_const x 0
  have hL : ∀ x, lineDeriv ℝ f x 1 * u x = deriv (deriv g) x * u x := by
    intro x
    rw [lineDeriv_one]
    by_cases hx : x ∈ tsupport u
    · rw [(hfg x hx).deriv_eq]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have hRr : ∀ x, lineDeriv ℝ u x (-1) * f x = -(deriv g x * deriv u x) := by
    intro x
    rw [lineDeriv_neg, lineDeriv_one]
    by_cases hx : x ∈ tsupport u
    · rw [(hfg x hx).self_of_nhds]; ring
    · rw [hdu0 x hx]; ring
  simp only [hL, hRr, integral_neg] at hibp
  linarith

end

end RecognitionPhysics.Derivation.Foundation.HeliumTrialIBP
