import Mathlib
import RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum.LightGroupN

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum

open Filter Topology

noncomputable section

theorem lg_qa_cd (n : Fin 3 → ℝ) : ContDiff ℝ 1 (fun s : ℝ => qa 0 (fun a => s * n a)) := by
  simp only [qa, cosSum, A0, A1, A2]
  fun_prop

theorem lg_qb_cd (n : Fin 3 → ℝ) : ContDiff ℝ 1 (fun s : ℝ => qb 0 (fun a => s * n a)) := by
  simp only [qb, cosSum, cosProd, A0, A1, A2]
  fun_prop

theorem lg_qc_cd (n : Fin 3 → ℝ) : ContDiff ℝ 1 (fun s : ℝ => qc 0 (fun a => s * n a)) := by
  simp only [qc, cosSum, cosProd]
  fun_prop

theorem lg_G_cd (n : Fin 3 → ℝ) : ContDiff ℝ 1 (fun s : ℝ => ltG (Real.cos (s * n 0 / 2)) (Real.cos (s * n 1 / 2)) (Real.cos (s * n 2 / 2)) (Real.cosh (s / 2))) := by
  unfold ltG
  fun_prop

theorem lg_RQ_cd (n : Fin 3 → ℝ) : ContDiff ℝ 1 (fun s : ℝ => ltR (ltAl (n 0) s) (ltAl (n 1) s) (ltAl (n 2) s) (ltBe s) - 8 * Real.cos (s * n 0 / 2) * Real.cos (s * n 1 / 2) * Real.cos (s * n 2 / 2) * Real.cosh (s / 2)) := by
  unfold ltR ltAl ltBe
  fun_prop

theorem lg_hd {f : ℝ → ℝ} (h : ContDiff ℝ 1 f) (s : ℝ) : HasDerivAt f (deriv f s) s :=
  ((h.differentiable (by norm_num)) s).hasDerivAt

theorem lg_deriv_lim {f : ℝ → ℝ} (h : ContDiff ℝ 1 f) : Tendsto (fun s => deriv f s) (𝓝[>] 0) (𝓝 (deriv f 0)) :=
  ((h.continuous_deriv le_rfl).tendsto 0).mono_left nhdsWithin_le_nhds

theorem lg_eq_GR (n : Fin 3 → ℝ) (s : ℝ) :
    deriv (fun s : ℝ => ltG (Real.cos (s * n 0 / 2)) (Real.cos (s * n 1 / 2)) (Real.cos (s * n 2 / 2)) (Real.cosh (s / 2))) s * (ltR (ltAl (n 0) s) (ltAl (n 1) s) (ltAl (n 2) s) (ltBe s) - 8 * Real.cos (s * n 0 / 2) * Real.cos (s * n 1 / 2) * Real.cos (s * n 2 / 2) * Real.cosh (s / 2)) + ltG (Real.cos (s * n 0 / 2)) (Real.cos (s * n 1 / 2)) (Real.cos (s * n 2 / 2)) (Real.cosh (s / 2)) * deriv (fun s : ℝ => ltR (ltAl (n 0) s) (ltAl (n 1) s) (ltAl (n 2) s) (ltBe s) - 8 * Real.cos (s * n 0 / 2) * Real.cos (s * n 1 / 2) * Real.cos (s * n 2 / 2) * Real.cosh (s / 2)) s = lgNd (ltAl (n 0) s) (ltAl (n 1) s) (ltAl (n 2) s) (ltBe s) (n 0 / 2 * Real.sin (s * n 0)) (n 1 / 2 * Real.sin (s * n 1)) (n 2 / 2 * Real.sin (s * n 2)) (Real.sinh s / 2) := by
  have hN := lg_N_deriv (lg_al_deriv (n 0) s) (lg_al_deriv (n 1) s) (lg_al_deriv (n 2) s) (lg_be_deriv s)
  have hGR := ((lg_hd (lg_G_cd n) s).mul (lg_hd (lg_RQ_cd n) s)).congr_of_eventuallyEq
    (f₁ := fun x => ltN (ltAl (n 0) x) (ltAl (n 1) x) (ltAl (n 2) x) (ltBe x)) (Eventually.of_forall (fun x => ?_))
  · exact hGR.unique hN
  · simp only [Pi.mul_apply]
    exact (lt_N_eq _ _ _ _).symm

theorem lg_eq_S (n : Fin 3 → ℝ) (s : ℝ) :
    deriv (fun s : ℝ => qa 0 (fun a => s * n a)) s * (Real.cosh (s / 2) * Real.cosh (s / 2)) + qa 0 (fun a => s * n a) * ((Real.sinh (s / 2) * (1 / 2)) * Real.cosh (s / 2) + Real.cosh (s / 2) * (Real.sinh (s / 2) * (1 / 2))) + (deriv (fun s : ℝ => qb 0 (fun a => s * n a)) s * Real.cosh (s / 2) + qb 0 (fun a => s * n a) * (Real.sinh (s / 2) * (1 / 2))) + deriv (fun s : ℝ => qc 0 (fun a => s * n a)) s = -4 * deriv (fun s : ℝ => ltG (Real.cos (s * n 0 / 2)) (Real.cos (s * n 1 / 2)) (Real.cos (s * n 2 / 2)) (Real.cosh (s / 2))) s := by
  have hW : HasDerivAt (fun x : ℝ => Real.cosh (x / 2)) (Real.sinh (s / 2) * (1 / 2)) s := ((hasDerivAt_id' s).div_const 2).cosh
  have h1 := (((lg_hd (lg_qa_cd n) s).mul (hW.mul hW)).add ((lg_hd (lg_qb_cd n) s).mul hW)).add (lg_hd (lg_qc_cd n) s)
  have h2 := ((lg_hd (lg_G_cd n) s).const_mul (-4)).congr_of_eventuallyEq
    (f₁ := ((((fun s : ℝ => qa 0 (fun a => s * n a)) * ((fun x : ℝ => Real.cosh (x / 2)) * fun x : ℝ => Real.cosh (x / 2))) +
      ((fun s : ℝ => qb 0 (fun a => s * n a)) * fun x : ℝ => Real.cosh (x / 2))) + (fun s : ℝ => qc 0 (fun a => s * n a)))) (Eventually.of_forall (fun x => ?_))
  · have := h1.unique h2
    simp only [Pi.mul_apply] at this
    linear_combination this
  · have h := lt_disp_cos (fun a => x * n a) (Real.cosh (x / 2))
    rw [disp_eq] at h
    simp only [Pi.add_apply, Pi.mul_apply]
    linear_combination h

theorem lg_root (n : Fin 3 → ℝ) (s : ℝ) : qa 0 (fun a => s * n a) * (upperRoot 0 (fun a => s * n a) * upperRoot 0 (fun a => s * n a)) + qb 0 (fun a => s * n a) * upperRoot 0 (fun a => s * n a) + qc 0 (fun a => s * n a) = 0 := by
  have h := (factors_explicit 0 (by norm_num) (fun a => s * n a)).2.2 (upperRoot 0 (fun a => s * n a))
  rw [disp_eq] at h
  linear_combination h

theorem lg_eq_U (n : Fin 3 → ℝ) (s : ℝ) (hU : DifferentiableAt ℝ (fun s : ℝ => upperRoot 0 (fun a => s * n a)) s) :
    deriv (fun s : ℝ => qa 0 (fun a => s * n a)) s * (upperRoot 0 (fun a => s * n a) * upperRoot 0 (fun a => s * n a)) + qa 0 (fun a => s * n a) * (deriv (fun s : ℝ => upperRoot 0 (fun a => s * n a)) s * upperRoot 0 (fun a => s * n a) + upperRoot 0 (fun a => s * n a) * deriv (fun s : ℝ => upperRoot 0 (fun a => s * n a)) s) + (deriv (fun s : ℝ => qb 0 (fun a => s * n a)) s * upperRoot 0 (fun a => s * n a) + qb 0 (fun a => s * n a) * deriv (fun s : ℝ => upperRoot 0 (fun a => s * n a)) s) + deriv (fun s : ℝ => qc 0 (fun a => s * n a)) s = 0 := by
  have hu := hU.hasDerivAt
  have h1 := (((lg_hd (lg_qa_cd n) s).mul (hu.mul hu)).add ((lg_hd (lg_qb_cd n) s).mul hu)).add (lg_hd (lg_qc_cd n) s)
  have h2 := (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
    (f₁ := ((((fun s : ℝ => qa 0 (fun a => s * n a)) * ((fun s : ℝ => upperRoot 0 (fun a => s * n a)) * (fun s : ℝ => upperRoot 0 (fun a => s * n a)))) + ((fun s : ℝ => qb 0 (fun a => s * n a)) * (fun s : ℝ => upperRoot 0 (fun a => s * n a)))) + (fun s : ℝ => qc 0 (fun a => s * n a)))) (Eventually.of_forall (fun x => ?_))
  · have := h1.unique h2
    simp only [Pi.mul_apply] at this
    linear_combination this
  · simp only [Pi.add_apply, Pi.mul_apply]
    exact lg_root n x

theorem lg_U_ge (n : Fin 3 → ℝ) (s : ℝ) : 1 ≤ upperRoot 0 (fun a => s * n a) := (factors_explicit 0 (by norm_num) (fun a => s * n a)).2.1

theorem lg_E_eq (n : Fin 3 → ℝ) :
    (fun s : ℝ => 2 * waveRate 0 (fun a => s * n a)) = fun s : ℝ => 2 * Real.log (upperRoot 0 (fun a => s * n a) + Real.sqrt (upperRoot 0 (fun a => s * n a) ^ 2 - 1)) := by
  funext s
  unfold waveRate rate
  rw [abs_of_pos (by linarith [lg_U_ge n s])]

theorem lg_eq_E (n : Fin 3 → ℝ) (s : ℝ) (hU : DifferentiableAt ℝ (fun s : ℝ => upperRoot 0 (fun a => s * n a)) s) (hU1 : 1 < upperRoot 0 (fun a => s * n a)) :
    deriv (fun s : ℝ => upperRoot 0 (fun a => s * n a)) s = Real.sinh (2 * waveRate 0 (fun a => s * n a) / 2) * (deriv (fun s : ℝ => 2 * waveRate 0 (fun a => s * n a)) s / 2) := by
  have hq : upperRoot 0 (fun a => s * n a) ^ 2 - 1 ≠ 0 := by nlinarith
  have hpos : 0 < upperRoot 0 (fun a => s * n a) + Real.sqrt (upperRoot 0 (fun a => s * n a) ^ 2 - 1) := by
    have := Real.sqrt_nonneg (upperRoot 0 (fun a => s * n a) ^ 2 - 1)
    linarith
  have hd : DifferentiableAt ℝ (fun s : ℝ => 2 * waveRate 0 (fun a => s * n a)) s := by
    rw [lg_E_eq n]
    exact ((hU.add (((hU.pow 2).sub_const 1).sqrt hq)).log hpos.ne').const_mul 2
  have h1 := (hd.hasDerivAt.div_const 2).cosh
  have h2 := h1.congr_of_eventuallyEq (f₁ := (fun s : ℝ => upperRoot 0 (fun a => s * n a))) (Eventually.of_forall (fun x => upper_eq_cosh_k _))
  exact hU.hasDerivAt.unique h2

theorem lg_U_diff (n : Fin 3 → ℝ) : ∀ᶠ s in 𝓝[>] (0 : ℝ), DifferentiableAt ℝ (fun s : ℝ => upperRoot 0 (fun a => s * n a)) s := by
  have hD : Tendsto (fun s : ℝ => qb 0 (fun a => s * n a) ^ 2 - 4 * qa 0 (fun a => s * n a) * qc 0 (fun a => s * n a)) (𝓝[>] 0) (𝓝 ((-32) ^ 2 - 4 * (-20) * 52)) :=
    ((lt_qb n).pow 2).sub (((lt_qa n).const_mul 4).mul (lt_qc n))
  have hpos := hD.eventually (lt_mem_nhds (show (0 : ℝ) < (-32) ^ 2 - 4 * (-20) * 52 by norm_num))
  filter_upwards [hpos] with s hs
  have ha : qa 0 (fun a => s * n a) < 0 := qa_neg 0 (by norm_num) _
  have hdQA := (lg_qa_cd n).differentiable (by norm_num) s
  have hdQB := (lg_qb_cd n).differentiable (by norm_num) s
  have hdQC := (lg_qc_cd n).differentiable (by norm_num) s
  unfold upperRoot
  refine DifferentiableAt.div (hdQB.neg.sub (DifferentiableAt.sqrt ((hdQB.pow 2).sub ((hdQA.const_mul 4).mul hdQC)) hs.ne'))
    (hdQA.const_mul 2) ?_
  show 2 * qa 0 (fun a => s * n a) ≠ 0
  linarith

def lgSh (y : ℝ) : ℝ := if y = 0 then 1 else Real.sinh y / y

theorem lg_sh_mul (y : ℝ) : Real.sinh y = y * lgSh y := by
  unfold lgSh
  split_ifs with h
  · simp [h]
  · field_simp

theorem lg_sh_lim : Tendsto lgSh (𝓝 0) (𝓝 1) := by
  have hd := Real.hasDerivAt_sinh 0
  rw [hasDerivAt_iff_tendsto_slope, Real.cosh_zero] at hd
  have h3 : Tendsto lgSh (𝓝[≠] 0) (𝓝 1) := by
    refine hd.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy0 : y ≠ 0 := hy
    simp [lgSh, hy0, slope_def_field, Real.sinh_zero]
  have h4 : Tendsto lgSh (pure 0) (𝓝 1) := by
    have := tendsto_pure_nhds lgSh 0
    rwa [show lgSh 0 = 1 by simp [lgSh]] at this
  rw [← nhdsNE_sup_pure (0 : ℝ)]
  exact h3.sup h4

theorem lg_sinh_sub (x y : ℝ) :
    Real.sinh x - Real.sinh y = 2 * Real.cosh ((x + y) / 2) * Real.sinh ((x - y) / 2) := by
  obtain ⟨a, b, rfl, rfl⟩ : ∃ a b : ℝ, x = a + b ∧ y = a - b := ⟨(x + y) / 2, (x - y) / 2, by ring, by ring⟩
  rw [show (a + b + (a - b)) / 2 = a by ring, show (a + b - (a - b)) / 2 = b by ring, Real.sinh_add, Real.sinh_sub]
  ring

theorem lg_E_ratio (n : Fin 3 → ℝ) (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) :
    Tendsto (fun s : ℝ => 2 * waveRate 0 (fun a => s * n a) / s) (𝓝[>] 0) (𝓝 1) := by
  have h4 : Tendsto (fun s : ℝ => s ^ 4) (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous (fun s : ℝ => s ^ 4) := by fun_prop
    exact bd_lim_eq ((h.tendsto 0).mono_left nhdsWithin_le_nhds) (by norm_num)
  have hsq : Tendsto (fun s : ℝ => (2 * waveRate 0 (fun a => s * n a) / s) ^ 2) (𝓝[>] 0) (𝓝 1) := by
    have L := (h4.mul (light_dir n hn)).const_sub 1
    refine bd_lim_eq (L.congr' ?_) (by ring)
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs0 : s ≠ 0 := ne_of_gt (Set.mem_Ioi.1 hs)
    field_simp
    ring
  have h := hsq.sqrt
  rw [Real.sqrt_one] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs0 : 0 < s := hs
  have hE := light_E_nonneg (fun a => s * n a)
  exact Real.sqrt_sq (div_nonneg hE hs0.le)

theorem lg_E_lim (n : Fin 3 → ℝ) (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) :
    Tendsto (fun s : ℝ => 2 * waveRate 0 (fun a => s * n a)) (𝓝[>] 0) (𝓝 0) := by
  have hs : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have L := (lg_E_ratio n hn).mul hs
  refine bd_lim_eq (L.congr' ?_) (by ring)
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs0 : s ≠ 0 := ne_of_gt (Set.mem_Ioi.1 hs)
  field_simp

theorem lg_Dn_lim (n : Fin 3 → ℝ) (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) :
    Tendsto (fun s : ℝ => Real.sinh (2 * waveRate 0 (fun a => s * n a) / 2) / s) (𝓝[>] 0) (𝓝 (1 / 2)) := by
  have hE2 : Tendsto (fun s : ℝ => 2 * waveRate 0 (fun a => s * n a) / 2) (𝓝[>] 0) (𝓝 0) := bd_lim_eq ((lg_E_lim n hn).div_const 2) (by norm_num)
  have L := ((lg_E_ratio n hn).div_const 2).mul (lg_sh_lim.comp hE2)
  refine bd_lim_eq (L.congr' ?_) (by norm_num)
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs0 : s ≠ 0 := ne_of_gt (Set.mem_Ioi.1 hs)
  simp only [Function.comp_apply]
  rw [lg_sh_mul (2 * waveRate 0 (fun a => s * n a) / 2)]
  field_simp

theorem lg_A_lim (n : Fin 3 → ℝ) (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) :
    Tendsto (fun s : ℝ => (Real.sinh (2 * waveRate 0 (fun a => s * n a) / 2) - Real.sinh (s / 2)) / s ^ 5) (𝓝[>] 0)
      (𝓝 (-((1 - (n 0 ^ 6 + n 1 ^ 6 + n 2 ^ 6)) / 60) / 4)) := by
  have hs : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hEl := lg_E_lim n hn
  have hp : Tendsto (fun s : ℝ => (2 * waveRate 0 (fun a => s * n a) + s) / 4) (𝓝[>] 0) (𝓝 0) := bd_lim_eq ((hEl.add hs).div_const 4) (by norm_num)
  have hq : Tendsto (fun s : ℝ => (2 * waveRate 0 (fun a => s * n a) - s) / 4) (𝓝[>] 0) (𝓝 0) := bd_lim_eq ((hEl.sub hs).div_const 4) (by norm_num)
  have hC : Tendsto (fun s : ℝ => Real.cosh ((2 * waveRate 0 (fun a => s * n a) + s) / 4)) (𝓝[>] 0) (𝓝 1) := by
    have := (Real.continuous_cosh.tendsto 0).comp hp
    rwa [Real.cosh_zero] at this
  have hR := (lg_E_ratio n hn).add_const 1
  have L := (((hC.mul ((light_dir n hn).neg.div hR (by norm_num))).mul (lg_sh_lim.comp hq)).const_mul (1 / 2))
  refine bd_lim_eq (L.congr' ?_) (by ring)
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs0 : 0 < s := hs
  have hE := light_E_nonneg (fun a => s * n a)
  simp only [Function.comp_apply, Pi.div_apply]
  rw [lg_sinh_sub, show (2 * waveRate 0 (fun a => s * n a) / 2 + s / 2) / 2 = (2 * waveRate 0 (fun a => s * n a) + s) / 4 by ring,
    show (2 * waveRate 0 (fun a => s * n a) / 2 - s / 2) / 2 = (2 * waveRate 0 (fun a => s * n a) - s) / 4 by ring, lg_sh_mul ((2 * waveRate 0 (fun a => s * n a) - s) / 4)]
  have h1 : 2 * waveRate 0 (fun a => s * n a) / s + 1 ≠ 0 := by
    have : 0 ≤ 2 * waveRate 0 (fun a => s * n a) / s := div_nonneg hE hs0.le
    linarith
  field_simp
  ring

theorem light_group (n : Fin 3 → ℝ) (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) :
    Tendsto (fun s : ℝ => (1 - deriv (fun s : ℝ => 2 * waveRate 0 (fun a => s * n a)) s) / s ^ 4) (𝓝[>] 0) (𝓝 ((1 - (n 0 ^ 6 + n 1 ^ 6 + n 2 ^ 6)) / 24)) := by
  have hs : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hC : Tendsto (fun s : ℝ => Real.cosh (s / 2)) (𝓝[>] 0) (𝓝 1) := by
    have h : Continuous (fun s : ℝ => Real.cosh (s / 2)) := by fun_prop
    refine bd_lim_eq ((h.tendsto 0).mono_left nhdsWithin_le_nhds) ?_
    simp
  have hWd : Tendsto (fun s : ℝ => (Real.sinh (s / 2) * (1 / 2))) (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous (fun s : ℝ => (Real.sinh (s / 2) * (1 / 2))) := by fun_prop
    refine bd_lim_eq ((h.tendsto 0).mono_left nhdsWithin_le_nhds) ?_
    simp
  have hu := lt_upper n

  have hS6 := lt_shell n hn
  have hG6 : Tendsto (fun s : ℝ => ltG (Real.cos (s * n 0 / 2)) (Real.cos (s * n 1 / 2)) (Real.cos (s * n 2 / 2)) (Real.cosh (s / 2)) / s ^ 6) (𝓝[>] 0)
      (𝓝 (-4 * (-3 / 5 * (1 - (n 0 ^ 6 + n 1 ^ 6 + n 2 ^ 6)) / -16) / -4)) := by
    refine (hS6.div_const (-4)).congr' ?_
    filter_upwards with s
    rw [lt_disp_cos]
    ring

  have hRQ := lt_RQ_lim n
  have hG5 : Tendsto (fun s : ℝ => deriv (fun s : ℝ => ltG (Real.cos (s * n 0 / 2)) (Real.cos (s * n 1 / 2)) (Real.cos (s * n 2 / 2)) (Real.cosh (s / 2))) s / s ^ 5) (𝓝[>] 0)
      (𝓝 ((6 * (-3 / 5 * (1 - (n 0 ^ 6 + n 1 ^ 6 + n 2 ^ 6))) - -4 * (-3 / 5 * (1 - (n 0 ^ 6 + n 1 ^ 6 + n 2 ^ 6)) / -16) / -4 * 0 * deriv (fun s : ℝ => ltR (ltAl (n 0) s) (ltAl (n 1) s) (ltAl (n 2) s) (ltBe s) - 8 * Real.cos (s * n 0 / 2) * Real.cos (s * n 1 / 2) * Real.cos (s * n 2 / 2) * Real.cosh (s / 2)) 0) / -16)) := by
    have L := ((lg_Nd_lim n hn).sub (((hG6.mul hs).mul (lg_deriv_lim (lg_RQ_cd n))))).div hRQ (by norm_num)
    refine L.congr' ?_
    have hne := hRQ.eventually (gt_mem_nhds (show (-16 : ℝ) < 0 by norm_num))
    filter_upwards [self_mem_nhdsWithin, hne] with s hs' hlt
    have hs0 : s ≠ 0 := ne_of_gt (Set.mem_Ioi.1 hs')
    have e := lg_eq_GR n s
    simp only [Pi.div_apply]
    rw [← e]
    generalize deriv (fun s : ℝ => ltG (Real.cos (s * n 0 / 2)) (Real.cos (s * n 1 / 2)) (Real.cos (s * n 2 / 2)) (Real.cosh (s / 2))) s = g at *
    generalize ltG (Real.cos (s * n 0 / 2)) (Real.cos (s * n 1 / 2)) (Real.cos (s * n 2 / 2)) (Real.cosh (s / 2)) = G at *
    generalize deriv (fun s : ℝ => ltR (ltAl (n 0) s) (ltAl (n 1) s) (ltAl (n 2) s) (ltBe s) - 8 * Real.cos (s * n 0 / 2) * Real.cos (s * n 1 / 2) * Real.cos (s * n 2 / 2) * Real.cosh (s / 2)) s = r at *
    generalize ltR (ltAl (n 0) s) (ltAl (n 1) s) (ltAl (n 2) s) (ltBe s) - 8 * Real.cos (s * n 0 / 2) * Real.cos (s * n 1 / 2) * Real.cos (s * n 2 / 2) * Real.cosh (s / 2) = d at *
    have hd : d ≠ 0 := hlt.ne
    field_simp
    ring

  have hden : Tendsto (fun s : ℝ => qa 0 (fun a => s * n a) * (Real.cosh (s / 2) + upperRoot 0 (fun a => s * n a)) + qb 0 (fun a => s * n a)) (𝓝[>] 0) (𝓝 (-20 * (1 + 1) + -32)) :=
    ((lt_qa n).mul (hC.add hu)).add (lt_qb n)
  have hd6 : Tendsto (fun s : ℝ => (upperRoot 0 (fun a => s * n a) - Real.cosh (s / 2)) / s ^ 6) (𝓝[>] 0)
      (𝓝 (-(-4 * (-3 / 5 * (1 - (n 0 ^ 6 + n 1 ^ 6 + n 2 ^ 6)) / -16)) / (-20 * (1 + 1) + -32))) := by
    have L := hS6.neg.div hden (by norm_num)
    refine L.congr' ?_
    have hne := hden.eventually (gt_mem_nhds (show (-20 * (1 + 1) + -32 : ℝ) < 0 by norm_num))
    filter_upwards [self_mem_nhdsWithin, hne] with s hs' hlt
    have hs0 : s ≠ 0 := ne_of_gt (Set.mem_Ioi.1 hs')
    have e := disp_factor_upper 0 (by norm_num) (fun a => s * n a) (Real.cosh (s / 2))
    simp only [Pi.div_apply]
    rw [e]
    generalize qa 0 (fun a => s * n a) * (Real.cosh (s / 2) + upperRoot 0 (fun a => s * n a)) + qb 0 (fun a => s * n a) = X at *
    have hX : X ≠ 0 := hlt.ne
    field_simp
    ring

  have hX := (((lg_deriv_lim (lg_qa_cd n)).mul (hu.add hC)).add (lg_deriv_lim (lg_qb_cd n))).add
    (((lt_qa n).const_mul 2).mul hWd)
  have hP : Tendsto (fun s : ℝ => (2 * qa 0 (fun a => s * n a) * upperRoot 0 (fun a => s * n a) + qb 0 (fun a => s * n a))) (𝓝[>] 0) (𝓝 (2 * -20 * 1 + -32)) := (((lt_qa n).const_mul 2).mul hu).add (lt_qb n)
  have L := ((lg_A_lim n hn).add ((((hG5.const_mul (-4)).add ((hd6.mul hs).mul hX)).const_mul 2).div hP (by norm_num))).div
    (lg_Dn_lim n hn) (by norm_num)
  refine bd_lim_eq (L.congr' ?_) (by ring)
  have hPne := hP.eventually (gt_mem_nhds (show (2 * -20 * 1 + -32 : ℝ) < 0 by norm_num))
  have hEr := (lg_E_ratio n hn).eventually (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  filter_upwards [self_mem_nhdsWithin, hPne, hEr, lg_U_diff n] with s hs' hPlt hEs hUd
  have hs0 : 0 < s := hs'
  have hEpos : 0 < 2 * waveRate 0 (fun a => s * n a) := by
    have := (div_pos_iff_of_pos_right hs0).1 hEs
    exact this
  have hU1 : 1 < upperRoot 0 (fun a => s * n a) := by
    rw [upper_eq_cosh_k]
    exact Real.one_lt_cosh.2 (by positivity)
  have hSh : 0 < Real.sinh (2 * waveRate 0 (fun a => s * n a) / 2) := Real.sinh_pos_iff.2 (by positivity)
  have eU := lg_eq_U n s hUd
  have eS := lg_eq_S n s
  have eE := lg_eq_E n s hUd hU1
  simp only [Pi.div_apply]
  have hg : deriv (fun s : ℝ => ltG (Real.cos (s * n 0 / 2)) (Real.cos (s * n 1 / 2)) (Real.cos (s * n 2 / 2)) (Real.cosh (s / 2))) s = -((2 * qa 0 (fun a => s * n a) * upperRoot 0 (fun a => s * n a) + qb 0 (fun a => s * n a)) * ((Real.sinh (s / 2) * (1 / 2)) - deriv (fun s : ℝ => upperRoot 0 (fun a => s * n a)) s) - (upperRoot 0 (fun a => s * n a) - Real.cosh (s / 2)) * (deriv (fun s : ℝ => qa 0 (fun a => s * n a)) s * (upperRoot 0 (fun a => s * n a) + Real.cosh (s / 2)) + deriv (fun s : ℝ => qb 0 (fun a => s * n a)) s + 2 * qa 0 (fun a => s * n a) * (Real.sinh (s / 2) * (1 / 2)))) / 4 := by
    linear_combination (1 / 4 : ℝ) * eS + (-1 / 4 : ℝ) * eU
  rw [hg]
  generalize deriv (fun s : ℝ => 2 * waveRate 0 (fun a => s * n a)) s = e' at *
  generalize deriv (fun s : ℝ => upperRoot 0 (fun a => s * n a)) s = u' at *
  subst eE
  generalize deriv (fun s : ℝ => qa 0 (fun a => s * n a)) s = a' at *
  generalize deriv (fun s : ℝ => qb 0 (fun a => s * n a)) s = b' at *
  generalize qa 0 (fun a => s * n a) = A at *
  generalize qb 0 (fun a => s * n a) = B at *
  generalize upperRoot 0 (fun a => s * n a) = Uv at *
  generalize Real.sinh (2 * waveRate 0 (fun a => s * n a) / 2) = Sh at *
  have hPne' : 2 * A * Uv + B ≠ 0 := hPlt.ne
  have hShne : Sh ≠ 0 := hSh.ne'
  have hs0' : s ≠ 0 := hs0.ne'
  field_simp
  ring

end

end RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum
