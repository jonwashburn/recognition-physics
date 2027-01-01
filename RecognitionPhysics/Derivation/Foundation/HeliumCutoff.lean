import RecognitionPhysics.Derivation.Foundation.AtomicForms
import RecognitionPhysics.Derivation.Foundation.VariationalGround

namespace RecognitionPhysics.Derivation.Foundation.HeliumCutoff

open MeasureTheory Set Metric Filter Topology AtomicForms VariationalGround

noncomputable section

def B : ContDiffBump (0 : Space 6) := ⟨1, 2, zero_lt_one, one_lt_two⟩

def eta (R : ℝ) (z : Space 6) : ℝ := B (R⁻¹ • z)

theorem eta_one {R : ℝ} (hR : 0 < R) {z : Space 6} (hz : ‖z‖ ≤ R) : eta R z = 1 := by
  apply B.one_of_mem_closedBall
  rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR]
  show R⁻¹ * ‖z‖ ≤ 1
  rw [inv_mul_le_iff₀ hR]; linarith

theorem eta_zero {R : ℝ} (hR : 0 < R) {z : Space 6} (hz : 2 * R ≤ ‖z‖) : eta R z = 0 := by
  unfold eta
  by_contra h
  have hmem : R⁻¹ • z ∈ Function.support B := h
  rw [B.support_eq, mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_pos hR] at hmem
  have : (2 : ℝ) ≤ R⁻¹ * ‖z‖ := by rw [le_inv_mul_iff₀ hR]; linarith
  exact absurd hmem (by show ¬ R⁻¹ * ‖z‖ < 2; linarith)

theorem eta_nonneg (R : ℝ) (z : Space 6) : 0 ≤ eta R z := B.nonneg

theorem eta_le_one (R : ℝ) (z : Space 6) : eta R z ≤ 1 := B.le_one

theorem eta_contDiff (R : ℝ) : ContDiff ℝ 1 (eta R) :=
  B.contDiff.comp (contDiff_const_smul R⁻¹)

theorem kin_B_bound : ∃ K, 0 ≤ K ∧ ∀ z, kineticDensity (fun w => B w) z ≤ K := by
  have hcont : Continuous fun z => kineticDensity (fun w => B w) z := by
    unfold kineticDensity
    have hf : Continuous fun z => fderiv ℝ (fun w => B w) z :=
      (B.contDiff (n := 1)).continuous_fderiv (by norm_num)
    exact continuous_finset_sum _ fun i _ =>
      ((hf.clm_apply continuous_const)).pow 2
  have hsupp : HasCompactSupport fun z => kineticDensity (fun w => B w) z := by
    have hfs : HasCompactSupport (fderiv ℝ fun w => B w) := B.hasCompactSupport.fderiv (𝕜 := ℝ)
    refine hfs.mono' ?_
    intro z hz
    by_contra h
    apply hz
    have h0 : fderiv ℝ (fun w => B w) z = 0 := by
      by_contra hne; exact h (subset_tsupport _ hne)
    simp [kineticDensity, h0]
  obtain ⟨K, hK⟩ := hcont.bounded_above_of_compact_support hsupp
  refine ⟨max K 0, le_max_right _ _, fun z => ((Real.le_norm_self _).trans (hK z)).trans (le_max_left _ _)⟩

theorem kin_eta_bound {K : ℝ} (hK : ∀ z, kineticDensity (fun w => B w) z ≤ K) {R : ℝ} (hR : 1 ≤ R)
    (z : Space 6) : kineticDensity (eta R) z ≤ K := by
  have hR0 : 0 < R := by linarith
  have h := kineticDensity_dilate (fun w => B w) R⁻¹ z
  have heq : kineticDensity (eta R) z = kineticDensity (fun w => B (R⁻¹ • w)) z := rfl
  rw [heq, h]
  have hKnn : 0 ≤ kineticDensity (fun w => B w) (R⁻¹ • z) :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have hl : (R⁻¹) ^ 2 ≤ 1 := by
    rw [inv_pow]; exact inv_le_one_of_one_le₀ (by nlinarith)
  calc (R⁻¹) ^ 2 * kineticDensity (fun w => B w) (R⁻¹ • z)
      ≤ 1 * kineticDensity (fun w => B w) (R⁻¹ • z) :=
        mul_le_mul_of_nonneg_right hl hKnn
    _ = kineticDensity (fun w => B w) (R⁻¹ • z) := one_mul _
    _ ≤ K := hK _

def cut (Φ : Space 6 → ℝ) (R : ℝ) (z : Space 6) : ℝ := Φ z * eta R z

theorem cut_eventuallyEq (Φ : Space 6 → ℝ) {R : ℝ} {z : Space 6} (hz : ‖z‖ < R) :
    cut Φ R =ᶠ[𝓝 z] Φ := by
  have hR : 0 < R := lt_of_le_of_lt (norm_nonneg _) hz
  have hopen : ball (0 : Space 6) R ∈ 𝓝 z := isOpen_ball.mem_nhds (by simpa using hz)
  filter_upwards [hopen] with w hw
  rw [mem_ball, dist_zero_right] at hw
  simp [cut, eta_one hR hw.le]

theorem kin_cut_eventually (Φ : Space 6 → ℝ) {R : ℝ} {z : Space 6} (hz : ‖z‖ < R) :
    kineticDensity (cut Φ R) z = kineticDensity Φ z := by
  unfold kineticDensity
  rw [(cut_eventuallyEq Φ hz).fderiv_eq]

theorem kin_cut_bound (Φ : Space 6 → ℝ) {K : ℝ} (hK : ∀ z, kineticDensity (fun w => B w) z ≤ K)
    {R : ℝ} (hR : 1 ≤ R) {z : Space 6} (hd : DifferentiableAt ℝ Φ z) :
    kineticDensity (cut Φ R) z ≤ 2 * kineticDensity Φ z + 2 * K * Φ z ^ 2 := by
  have hde : DifferentiableAt ℝ (eta R) z := (eta_contDiff R).differentiable (by norm_num) z
  have hfd : fderiv ℝ (cut Φ R) z = Φ z • fderiv ℝ (eta R) z + eta R z • fderiv ℝ Φ z := by
    have : cut Φ R = Φ * eta R := rfl
    rw [this, (hd.hasFDerivAt.mul hde.hasFDerivAt).fderiv]
  have hkη := kin_eta_bound hK hR z
  have h0 := eta_nonneg R z
  have h1 := eta_le_one R z
  unfold kineticDensity at hkη ⊢
  rw [hfd]
  have hterm : ∀ i : Fin 6, ((Φ z • fderiv ℝ (eta R) z + eta R z • fderiv ℝ Φ z)
      (EuclideanSpace.single i 1)) ^ 2 ≤
      2 * (fderiv ℝ Φ z (EuclideanSpace.single i 1)) ^ 2 +
        2 * Φ z ^ 2 * (fderiv ℝ (eta R) z (EuclideanSpace.single i 1)) ^ 2 := by
    intro i
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    set a := fderiv ℝ Φ z (EuclideanSpace.single i 1)
    set b := fderiv ℝ (eta R) z (EuclideanSpace.single i 1)
    have hη2 : eta R z ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg (Φ z * b - eta R z * a), sq_nonneg a, sq_nonneg (Φ z * b),
      mul_le_mul_of_nonneg_right hη2 (sq_nonneg a)]
  calc ∑ i, ((Φ z • fderiv ℝ (eta R) z + eta R z • fderiv ℝ Φ z) (EuclideanSpace.single i 1)) ^ 2
      ≤ ∑ i : Fin 6, (2 * (fderiv ℝ Φ z (EuclideanSpace.single i 1)) ^ 2 +
          2 * Φ z ^ 2 * (fderiv ℝ (eta R) z (EuclideanSpace.single i 1)) ^ 2) :=
        Finset.sum_le_sum fun i _ => hterm i
    _ = 2 * ∑ i : Fin 6, (fderiv ℝ Φ z (EuclideanSpace.single i 1)) ^ 2 +
          2 * Φ z ^ 2 * ∑ i : Fin 6, (fderiv ℝ (eta R) z (EuclideanSpace.single i 1)) ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ 2 * ∑ i : Fin 6, (fderiv ℝ Φ z (EuclideanSpace.single i 1)) ^ 2 + 2 * K * Φ z ^ 2 := by
        have : 2 * Φ z ^ 2 * ∑ i : Fin 6, (fderiv ℝ (eta R) z (EuclideanSpace.single i 1)) ^ 2 ≤
            2 * Φ z ^ 2 * K := mul_le_mul_of_nonneg_left hkη (by positivity)
        linarith

theorem cut_eventually (Φ : Space 6 → ℝ) (z : Space 6) :
    ∀ᶠ n : ℕ in atTop, cut Φ (n + 1) z = Φ z := by
  filter_upwards [eventually_ge_atTop ⌈‖z‖⌉₊] with n hn
  have : ‖z‖ ≤ (n : ℝ) + 1 := by
    have := Nat.le_ceil ‖z‖
    have h2 : (⌈‖z‖⌉₊ : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  simp [cut, eta_one (by positivity : (0 : ℝ) < n + 1) this]

theorem tendsto_weighted (Φ : Space 6 → ℝ) (hcont : Continuous Φ) (w : Space 6 → ℝ)
    (hwm : Measurable w) (hw : ∀ z, 0 ≤ w z) (hint : Integrable fun z => Φ z ^ 2 * w z) :
    Tendsto (fun n : ℕ => integ fun z => cut Φ (n + 1) z ^ 2 * w z) atTop
      (𝓝 (integ fun z => Φ z ^ 2 * w z)) := by
  unfold integ
  refine tendsto_integral_of_dominated_convergence (fun z => Φ z ^ 2 * w z) (fun n => ?_) hint
    (fun n => ?_) ?_
  · exact (((hcont.mul (eta_contDiff _).continuous).pow 2).measurable.mul hwm).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun z => ?_
    have h0 := eta_nonneg (n + 1 : ℝ) z
    have h1 := eta_le_one (n + 1 : ℝ) z
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hw z))]
    simp only [cut, mul_pow]
    have : eta (n + 1 : ℝ) z ^ 2 ≤ 1 := by nlinarith
    nlinarith [mul_nonneg (sq_nonneg (Φ z)) (hw z)]
  · refine Filter.Eventually.of_forall fun z => ?_
    exact tendsto_const_nhds.congr' ((cut_eventually Φ z).mono fun n hn => by simp only [hn])

theorem tendsto_kin (Φ : Space 6 → ℝ) (hdiff : ∀ᵐ z, DifferentiableAt ℝ Φ z)
    (hK : Integrable (kineticDensity Φ)) (hN : Integrable fun z => Φ z ^ 2) :
    Tendsto (fun n : ℕ => integ (kineticDensity (cut Φ (n + 1)))) atTop
      (𝓝 (integ (kineticDensity Φ))) := by
  obtain ⟨KB, hKB0, hKB⟩ := kin_B_bound
  unfold integ
  refine tendsto_integral_of_dominated_convergence
    (fun z => 2 * kineticDensity Φ z + 2 * KB * Φ z ^ 2) (fun n => ?_)
    ((hK.const_mul 2).add (hN.const_mul (2 * KB))) (fun n => ?_) ?_
  · unfold kineticDensity
    exact (Finset.measurable_sum _ fun i _ =>
      (measurable_fderiv_apply_const ℝ _ _).pow_const 2).aestronglyMeasurable
  · filter_upwards [hdiff] with z hz
    have hnn : 0 ≤ kineticDensity (cut Φ (n + 1)) z := Finset.sum_nonneg fun i _ => sq_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact kin_cut_bound Φ hKB (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith) hz
  · refine Filter.Eventually.of_forall fun z => ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈‖z‖⌉₊] with n hn
    have : ‖z‖ < (n : ℝ) + 1 := by
      have := Nat.le_ceil ‖z‖
      have h2 : (⌈‖z‖⌉₊ : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    exact (kin_cut_eventually Φ this).symm

theorem cut_lipschitz (Φ : Space 6 → ℝ) (hcont : Continuous Φ)
    (hlip : ∀ ρ : ℝ, ∃ L, LipschitzOnWith L Φ (closedBall 0 ρ)) {R : ℝ} (hR : 0 < R) :
    ∃ C, LipschitzWith C (cut Φ R) := by
  obtain ⟨L, hL⟩ := hlip (2 * R + 1)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Space 6) (2 * R + 1)).exists_bound_of_continuousOn
    hcont.continuousOn
  have hsupp : HasCompactSupport (eta R) := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Space 6) (2 * R)) fun z hz => ?_
    rw [mem_closedBall, dist_zero_right, not_le] at hz
    exact eta_zero hR hz.le
  obtain ⟨Lη, hη⟩ := (eta_contDiff R).lipschitzWith_of_hasCompactSupport hsupp one_ne_zero
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 (mem_closedBall_self (by linarith)))
  refine ⟨Real.toNNReal (M * Lη + L + M), LipschitzWith.of_dist_le' fun x y => ?_⟩
  have hLη := hη.dist_le_mul x y
  have hd0 : 0 ≤ dist x y := dist_nonneg
  have hK0 : 0 ≤ M * Lη + (L : ℝ) + M := by positivity
  simp only [cut, Real.dist_eq]
  by_cases hx : x ∈ closedBall (0 : Space 6) (2 * R + 1)
  · by_cases hy : y ∈ closedBall (0 : Space 6) (2 * R + 1)
    · have hΦ := hL.dist_le_mul x hx y hy
      rw [Real.dist_eq] at hΦ hLη
      have hMx : |Φ x| ≤ M := by simpa [Real.norm_eq_abs] using hM x hx
      have hηy : |eta R y| ≤ 1 := by
        rw [abs_of_nonneg (eta_nonneg R y)]; exact eta_le_one R y
      calc |Φ x * eta R x - Φ y * eta R y|
          = |Φ x * (eta R x - eta R y) + eta R y * (Φ x - Φ y)| := by ring_nf
        _ ≤ |Φ x| * |eta R x - eta R y| + |eta R y| * |Φ x - Φ y| := by
            rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
        _ ≤ M * (Lη * dist x y) + 1 * (L * dist x y) := by
            gcongr
        _ ≤ (M * Lη + L + M) * dist x y := by nlinarith
    · have hy0 : eta R y = 0 := by
        rw [mem_closedBall, dist_zero_right, not_le] at hy; exact eta_zero hR (by linarith)
      rw [hy0, mul_zero, sub_zero]
      by_cases hx2 : 2 * R ≤ ‖x‖
      · rw [eta_zero hR hx2, mul_zero, abs_zero]; positivity
      · push_neg at hx2
        rw [mem_closedBall, dist_zero_right, not_le] at hy
        have hdist : 1 ≤ dist x y := by
          have := norm_sub_norm_le y x
          rw [dist_comm, dist_eq_norm]; linarith
        have hMx : |Φ x| ≤ M := by simpa [Real.norm_eq_abs] using hM x hx
        calc |Φ x * eta R x| = |Φ x| * eta R x := by
              rw [abs_mul, abs_of_nonneg (eta_nonneg R x)]
          _ ≤ M * 1 := mul_le_mul hMx (eta_le_one R x) (eta_nonneg R x) hM0
          _ ≤ M * dist x y := by nlinarith
          _ ≤ (M * Lη + L + M) * dist x y := by
              nlinarith [mul_nonneg (add_nonneg (mul_nonneg hM0 (NNReal.coe_nonneg Lη)) (NNReal.coe_nonneg L)) hd0]
  · have hx0 : eta R x = 0 := by
      rw [mem_closedBall, dist_zero_right, not_le] at hx; exact eta_zero hR (by linarith)
    rw [hx0, mul_zero, zero_sub, abs_neg]
    by_cases hy2 : 2 * R ≤ ‖y‖
    · rw [eta_zero hR hy2, mul_zero, abs_zero]; positivity
    · push_neg at hy2
      rw [mem_closedBall, dist_zero_right, not_le] at hx
      have hdist : 1 ≤ dist x y := by
        have := norm_sub_norm_le x y
        rw [dist_eq_norm]; linarith
      have hy : y ∈ closedBall (0 : Space 6) (2 * R + 1) := by
        rw [mem_closedBall, dist_zero_right]; linarith
      have hMy : |Φ y| ≤ M := by simpa [Real.norm_eq_abs] using hM y hy
      calc |Φ y * eta R y| = |Φ y| * eta R y := by
            rw [abs_mul, abs_of_nonneg (eta_nonneg R y)]
        _ ≤ M * 1 := mul_le_mul hMy (eta_le_one R y) (eta_nonneg R y) hM0
        _ ≤ M * dist x y := by nlinarith
        _ ≤ (M * Lη + L + M) * dist x y := by
            nlinarith [mul_nonneg (add_nonneg (mul_nonneg hM0 (NNReal.coe_nonneg Lη)) (NNReal.coe_nonneg L)) hd0]

theorem cut_admissible (Φ : Space 6 → ℝ) (hcont : Continuous Φ)
    (hlip : ∀ ρ : ℝ, ∃ L, LipschitzOnWith L Φ (closedBall 0 ρ)) {z0 : Space 6} (hz0 : Φ z0 ≠ 0)
    {R : ℝ} (hR : 0 < R) (hzR : ‖z0‖ ≤ R) : Admissible (cut Φ R) := by
  refine ⟨cut_lipschitz Φ hcont hlip hR, ?_, z0, ?_⟩
  · refine HasCompactSupport.intro (isCompact_closedBall (0 : Space 6) (2 * R)) fun z hz => ?_
    rw [mem_closedBall, dist_zero_right, not_le] at hz
    simp [cut, eta_zero hR hz.le]
  · simp [cut, eta_one hR hzR, hz0]

theorem ground_le_decaying (c g Z : ℝ) (Φ : Space 6 → ℝ) (hcont : Continuous Φ)
    (hdiff : ∀ᵐ z, DifferentiableAt ℝ Φ z)
    (hlip : ∀ ρ : ℝ, ∃ L, LipschitzOnWith L Φ (closedBall 0 ρ))
    (hK : Integrable (kineticDensity Φ)) (hN : Integrable fun z => Φ z ^ 2)
    (h1 : Integrable fun z => Φ z ^ 2 * (r1 z)⁻¹) (h2 : Integrable fun z => Φ z ^ 2 * (r2 z)⁻¹)
    (h12 : Integrable fun z => Φ z ^ 2 * (r12 z)⁻¹) {z0 : Space 6} (hz0 : Φ z0 ≠ 0)
    (hb : BoundedBelow (heliumProblem c g Z)) :
    groundEnergy (heliumProblem c g Z) ≤ heliumEnergy c g Z Φ / normSq Φ := by
  have hr1 : Measurable fun z : Space 6 => (r1 z)⁻¹ := by unfold r1; fun_prop
  have hr2 : Measurable fun z : Space 6 => (r2 z)⁻¹ := by unfold r2; fun_prop
  have hr12 : Measurable fun z : Space 6 => (r12 z)⁻¹ := by unfold r12; fun_prop
  have hdivform : ∀ (F : Space 6 → ℝ) (r : Space 6 → ℝ),
      (integ fun z => F z ^ 2 / r z) = integ fun z => F z ^ 2 * (r z)⁻¹ := fun F r => by
    simp [div_eq_mul_inv]
  have tN : Tendsto (fun n : ℕ => normSq (cut Φ (n + 1))) atTop (𝓝 (normSq Φ)) := by
    have := tendsto_weighted Φ hcont (fun _ => 1) measurable_const (fun _ => zero_le_one)
      (by simpa using hN)
    simpa [normSq] using this
  have tE : Tendsto (fun n : ℕ => heliumEnergy c g Z (cut Φ (n + 1))) atTop
      (𝓝 (heliumEnergy c g Z Φ)) := by
    unfold heliumEnergy
    simp only [hdivform]
    refine (((tendsto_kin Φ hdiff hK hN).const_mul c).sub ?_).sub ?_ |>.add ?_
    · exact (tendsto_weighted Φ hcont _ hr1 (fun z => inv_nonneg.mpr (Real.sqrt_nonneg _)) h1).const_mul _
    · exact (tendsto_weighted Φ hcont _ hr2 (fun z => inv_nonneg.mpr (Real.sqrt_nonneg _)) h2).const_mul _
    · exact (tendsto_weighted Φ hcont _ hr12 (fun z => inv_nonneg.mpr (Real.sqrt_nonneg _)) h12).const_mul _
  have hpos : 0 < normSq Φ := by
    unfold normSq integ
    have hnn : 0 ≤ fun z => Φ z ^ 2 := fun z => sq_nonneg _
    rw [integral_pos_iff_support_of_nonneg hnn hN]
    have hopen : IsOpen (Function.support fun z => Φ z ^ 2) := (hcont.pow 2).isOpen_support
    exact hopen.measure_pos volume ⟨z0, by simpa using hz0⟩
  have hlim := tE.div tN hpos.ne'
  apply ge_of_tendsto hlim
  filter_upwards [eventually_ge_atTop ⌈‖z0‖⌉₊] with n hn
  have hzR : ‖z0‖ ≤ (n : ℝ) + 1 := by
    have := Nat.le_ceil ‖z0‖
    have h2 : (⌈‖z0‖⌉₊ : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  exact ground_le (heliumProblem c g Z) hb (cut_admissible Φ hcont hlip hz0 (by positivity) hzR)

end

end RecognitionPhysics.Derivation.Foundation.HeliumCutoff
