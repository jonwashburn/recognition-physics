import RecognitionPhysics.Derivation.Foundation.HeliumTrialGlue
import RecognitionPhysics.Derivation.Foundation.HeliumCutoff
import RecognitionPhysics.Derivation.Foundation.HylleraasIterated
import RecognitionPhysics.Derivation.Foundation.HylleraasSTU

/-!
# An upper bound for a two-electron problem

The trial gives an upper bound under the stated lower boundedness
premise. An upper bound alone gives no error interval.
-/

namespace RecognitionPhysics.Derivation.Foundation.HeliumUpper

open MeasureTheory Set Real HylleraasPolyAlg HeliumTrial13 HeliumTrialGlue HylleraasEnergy
  HylleraasIterated HylleraasSTU HylleraasOuter

noncomputable section

def Dom (a b c : ℝ) : Prop := 0 < a ∧ 0 < b ∧ |a - b| < c ∧ c < a + b

theorem Dom.c_pos {a b c : ℝ} (h : Dom a b c) : 0 < c := lt_of_le_of_lt (abs_nonneg _) h.2.2.1

theorem dom_of_stu {s u t : ℝ} (_hu : 0 < u) (hus : u < s) (h1 : -u < t) (h2 : t < u) :
    Dom ((s + t) / 2) ((s - t) / 2) u := by
  refine ⟨by linarith, by linarith, ?_, by linarith⟩
  rw [show (s + t) / 2 - (s - t) / 2 = t by ring, abs_lt]
  exact ⟨h1, h2⟩

theorem reduced_eval (f : ℝ → ℝ → ℝ → ℝ) (hfm : Measurable fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2)
    (L : PolyL) {ζ : ℚ} (hζ : (0 : ℝ) < ζ)
    (hid : ∀ a b c, Dom a b c → a * b * c * f a b c = ev L (a + b) (a - b) c * exp (-((ζ : ℝ) * (a + b))))
    (hnn : ∀ a b c, Dom a b c → 0 ≤ f a b c) :
    reduced (fun a b c => ENNReal.ofReal (f a b c)) =
      C₃ * ENNReal.ofReal (2 * Real.pi) * (ENNReal.ofReal (1 / 2) * ENNReal.ofReal (integQ L ζ)) := by
  rw [reduced_iterated _ (ENNReal.measurable_ofReal.comp hfm)]
  congr 1
  have hG : Measurable fun p : ℝ × ℝ × ℝ => ENNReal.ofReal (p.1 * p.2.1 * p.2.2 * f p.1 p.2.1 p.2.2) :=
    ENNReal.measurable_ofReal.comp ((by fun_prop : Measurable fun p : ℝ × ℝ × ℝ => p.1 * p.2.1 * p.2.2).mul hfm)
  have step1 : ∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal a * ∫⁻ b in Ioi (0 : ℝ), ∫⁻ c in Ioo |a - b| (a + b),
        ENNReal.ofReal (b * c) * ENNReal.ofReal (f a b c) =
      ∫⁻ a in Ioi (0 : ℝ), ∫⁻ b in Ioi (0 : ℝ), ∫⁻ c in Ioo |a - b| (a + b),
        ENNReal.ofReal (a * b * c * f a b c) := by
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro a ha
    beta_reduce
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro b hb
    beta_reduce
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply setLIntegral_congr_fun measurableSet_Ioo
    intro c hc
    beta_reduce
    have hc0 : 0 < c := lt_of_le_of_lt (abs_nonneg _) hc.1
    have ha0 : (0 : ℝ) < a := ha
    have hb0 : (0 : ℝ) < b := hb
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul ha0.le]
    congr 1; ring
  rw [step1, domain_stu _ hG]
  congr 1
  rw [← lintegral_list L hζ]
  · apply setLIntegral_congr_fun measurableSet_Ioi
    intro s _
    apply setLIntegral_congr_fun measurableSet_Ioo
    intro u hu
    apply setLIntegral_congr_fun measurableSet_Ioo
    intro t ht
    have hd := dom_of_stu hu.1 hu.2 ht.1 ht.2
    beta_reduce
    rw [hid _ _ _ hd, show (s + t) / 2 + (s - t) / 2 = s by ring,
      show (s + t) / 2 - (s - t) / 2 = t by ring]
  · intro s u t hu hus h1 h2
    have hd := dom_of_stu hu hus h1 h2
    have := hid _ _ _ hd
    rw [show (s + t) / 2 + (s - t) / 2 = s by ring, show (s + t) / 2 - (s - t) / 2 = t by ring] at this
    rw [← this]
    have ha := hd.1
    have hb := hd.2.1
    have hc := hd.c_pos
    have := hnn _ _ _ hd
    positivity

theorem kinH_nonneg (ψ : ℝ × ℝ × ℝ → ℝ) {a b c : ℝ} (h : Dom a b c) : 0 ≤ kinH ψ a b c := by
  obtain ⟨ha, hb, hab, hc2⟩ := h
  have hc : 0 < c := lt_of_le_of_lt (abs_nonneg _) hab
  rw [abs_lt] at hab
  simp only [kinH]
  set L1 := fderiv ℝ ψ (a, b, c) (1, 0, 0)
  set L2 := fderiv ℝ ψ (a, b, c) (0, 1, 0)
  set L3 := fderiv ℝ ψ (a, b, c) (0, 0, 1)
  set k1 := (a ^ 2 - b ^ 2 + c ^ 2) / (2 * a * c) with hk1
  set k2 := (b ^ 2 - a ^ 2 + c ^ 2) / (2 * b * c) with hk2
  have hk1b : k1 ^ 2 ≤ 1 := by
    rw [hk1, div_pow, div_le_one (by positivity)]
    have f1 : 0 < b ^ 2 - (a - c) ^ 2 := by nlinarith
    have f2 : 0 < (a + c) ^ 2 - b ^ 2 := by nlinarith
    nlinarith [mul_pos f1 f2]
  have hk2b : k2 ^ 2 ≤ 1 := by
    rw [hk2, div_pow, div_le_one (by positivity)]
    have f1 : 0 < a ^ 2 - (b - c) ^ 2 := by nlinarith
    have f2 : 0 < (b + c) ^ 2 - a ^ 2 := by nlinarith
    nlinarith [mul_pos f1 f2]
  have heq : L1 ^ 2 + L2 ^ 2 + 2 * L3 ^ 2 + L1 * L3 * (a ^ 2 - b ^ 2 + c ^ 2) / (a * c) +
      L2 * L3 * (b ^ 2 - a ^ 2 + c ^ 2) / (b * c) =
      (L1 + k1 * L3) ^ 2 + (1 - k1 ^ 2) * L3 ^ 2 + ((L2 + k2 * L3) ^ 2 + (1 - k2 ^ 2) * L3 ^ 2) := by
    rw [hk1, hk2]; field_simp; ring
  rw [heq]
  have h1 : 0 ≤ (1 - k1 ^ 2) * L3 ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have h2 : 0 ≤ (1 - k2 ^ 2) * L3 ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  positivity

open AtomicForms HylleraasSix VariationalGround HeliumCutoff

def Phi (z : Space 6) : ℝ := psi P13 zeta13 (r1 z, r2 z, r12 z)

theorem zeta13_pos : (0 : ℝ) < (zeta13 : ℝ) := by norm_num [zeta13]

theorem nV1 : 0 ≤ integQ (listV1 P13) zeta13 := by
  rw [HeliumTrial13.integral_V1]
  decide +kernel
theorem nV2 : 0 ≤ integQ (listV2 P13) zeta13 := by
  rw [HeliumTrial13.integral_V2]
  decide +kernel
theorem nVee : 0 ≤ integQ (listVee P13) zeta13 := by
  rw [HeliumTrial13.integral_Vee]
  decide +kernel
theorem nK : 0 ≤ integQ (listK P13 zeta13) zeta13 := by
  rw [HeliumTrial13.kinetic_sum]
  decide +kernel

theorem C3_pos : 0 < C₃ := by
  unfold C₃
  rw [Measure.toSphere_apply_univ, finrank_space3]
  exact ENNReal.mul_pos (by norm_num) (Metric.measure_ball_pos _ _ one_pos).ne'

theorem C3_ne_top : C₃ ≠ ⊤ := measure_ne_top _ _

theorem psi_meas : Measurable fun p : ℝ × ℝ × ℝ => psi P13 zeta13 (p.1, p.2.1, p.2.2) :=
  (psi_contDiff P13 zeta13).continuous.measurable

def κ0 : ℝ := C₃.toReal * (2 * Real.pi) * (1 / 2)

theorem κ0_pos : 0 < κ0 := by
  unfold κ0
  have := ENNReal.toReal_pos C3_pos.ne' C3_ne_top
  positivity

theorem toReal_eval (X : ℚ) (hX : 0 ≤ X) :
    (C₃ * ENNReal.ofReal (2 * Real.pi) * (ENNReal.ofReal (1 / 2) * ENNReal.ofReal (X : ℝ))).toReal =
      κ0 * X := by
  have hX' : (0 : ℝ) ≤ X := by exact_mod_cast hX
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal hX']
  unfold κ0; ring

theorem normSq_Phi : normSq Phi = κ0 * integQ (listN P13) zeta13 := by
  have h := integ_reduced (fun a b c => psi P13 zeta13 (a, b, c) ^ 2) (psi_meas.pow_const 2)
    (fun z => sq_nonneg _)
  unfold normSq
  rw [show (fun z => Phi z ^ 2) = fun z => psi P13 zeta13 (r1 z, r2 z, r12 z) ^ 2 from rfl, h,
    reduced_eval _ (psi_meas.pow_const 2) (listN P13) zeta13_pos
      (fun a b c _ => id_N P13 zeta13 a b c) (fun a b c _ => sq_nonneg _),
    toReal_eval _ norm13_pos.le]

theorem pot1_Phi : (integ fun z => Phi z ^ 2 / r1 z) = κ0 * integQ (listV1 P13) zeta13 := by
  have hm : Measurable fun p : ℝ × ℝ × ℝ => psi P13 zeta13 (p.1, p.2.1, p.2.2) ^ 2 / p.1 :=
    (psi_meas.pow_const 2).div measurable_fst
  have h := integ_reduced (fun a b c => psi P13 zeta13 (a, b, c) ^ 2 / a) hm
    (fun z => div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))
  rw [show (fun z => Phi z ^ 2 / r1 z) = fun z => psi P13 zeta13 (r1 z, r2 z, r12 z) ^ 2 / r1 z from rfl, h,
    reduced_eval _ hm (listV1 P13) zeta13_pos
      (fun a b c hd => id_V1 P13 zeta13 hd.1.ne' b c)
      (fun a b c hd => div_nonneg (sq_nonneg _) hd.1.le),
    toReal_eval _ nV1]

theorem pot2_Phi : (integ fun z => Phi z ^ 2 / r2 z) = κ0 * integQ (listV2 P13) zeta13 := by
  have hm : Measurable fun p : ℝ × ℝ × ℝ => psi P13 zeta13 (p.1, p.2.1, p.2.2) ^ 2 / p.2.1 :=
    (psi_meas.pow_const 2).div (measurable_fst.comp measurable_snd)
  have h := integ_reduced (fun a b c => psi P13 zeta13 (a, b, c) ^ 2 / b) hm
    (fun z => div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))
  rw [show (fun z => Phi z ^ 2 / r2 z) = fun z => psi P13 zeta13 (r1 z, r2 z, r12 z) ^ 2 / r2 z from rfl, h,
    reduced_eval _ hm (listV2 P13) zeta13_pos
      (fun a b c hd => id_V2 P13 zeta13 a hd.2.1.ne' c)
      (fun a b c hd => div_nonneg (sq_nonneg _) hd.2.1.le),
    toReal_eval _ nV2]

theorem pot12_Phi : (integ fun z => Phi z ^ 2 / r12 z) = κ0 * integQ (listVee P13) zeta13 := by
  have hm : Measurable fun p : ℝ × ℝ × ℝ => psi P13 zeta13 (p.1, p.2.1, p.2.2) ^ 2 / p.2.2 :=
    (psi_meas.pow_const 2).div (measurable_snd.comp measurable_snd)
  have h := integ_reduced (fun a b c => psi P13 zeta13 (a, b, c) ^ 2 / c) hm
    (fun z => div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))
  rw [show (fun z => Phi z ^ 2 / r12 z) = fun z => psi P13 zeta13 (r1 z, r2 z, r12 z) ^ 2 / r12 z from rfl, h,
    reduced_eval _ hm (listVee P13) zeta13_pos
      (fun a b c hd => id_Vee P13 zeta13 a b hd.c_pos.ne')
      (fun a b c hd => div_nonneg (sq_nonneg _) hd.c_pos.le),
    toReal_eval _ nVee]

theorem kinH_meas (ψ : ℝ × ℝ × ℝ → ℝ) : Measurable fun p : ℝ × ℝ × ℝ => kinH ψ p.1 p.2.1 p.2.2 := by
  unfold kinH
  have h1 := measurable_fderiv_apply_const ℝ ψ ((1 : ℝ), (0 : ℝ), (0 : ℝ))
  have h2 := measurable_fderiv_apply_const ℝ ψ ((0 : ℝ), (1 : ℝ), (0 : ℝ))
  have h3 := measurable_fderiv_apply_const ℝ ψ ((0 : ℝ), (0 : ℝ), (1 : ℝ))
  simp only [Prod.mk.eta]
  fun_prop

theorem kin_Phi : integ (kineticDensity Phi) = κ0 * integQ (listK P13 zeta13) zeta13 := by
  have h := kinetic_reduced (psi P13 zeta13) (psi_differentiable P13 zeta13) (kinH_meas _)
  rw [show Phi = fun w => psi P13 zeta13 (r1 w, r2 w, r12 w) from rfl, h,
    reduced_eval _ (kinH_meas _) (listK P13 zeta13) zeta13_pos
      (fun a b c hd => id_K P13 zeta13 hd.1.ne' hd.2.1.ne' hd.c_pos.ne')
      (fun a b c hd => kinH_nonneg _ hd),
    toReal_eval _ nK]

theorem rayleigh_Phi : heliumEnergy (1 / 2) 1 2 Phi / normSq Phi ≤ -(29036 / 10000) := by
  have hN := norm13_pos
  have hNr : (0 : ℝ) < integQ (listN P13) zeta13 := by exact_mod_cast hN
  have hc := cert
  unfold num at hc
  have hcr : ((integQ (listK P13 zeta13) zeta13 / 2 - 2 * integQ (listV1 P13) zeta13 -
      2 * integQ (listV2 P13) zeta13 + integQ (listVee P13) zeta13 +
      29036 / 10000 * integQ (listN P13) zeta13 : ℚ) : ℝ) ≤ 0 := by exact_mod_cast hc
  push_cast at hcr
  unfold heliumEnergy
  rw [kin_Phi, pot1_Phi, pot2_Phi, pot12_Phi, normSq_Phi, div_le_iff₀ (mul_pos κ0_pos hNr)]
  have hk := κ0_pos
  nlinarith [mul_le_mul_of_nonneg_left hcr hk.le]

theorem reduced_ne_top (X : ℚ) :
    C₃ * ENNReal.ofReal (2 * Real.pi) * (ENNReal.ofReal (1 / 2) * ENNReal.ofReal (X : ℝ)) ≠ ⊤ :=
  ENNReal.mul_ne_top (ENNReal.mul_ne_top C3_ne_top ENNReal.ofReal_ne_top)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)

theorem integrable_reduced (f : ℝ → ℝ → ℝ → ℝ) (hfm : Measurable fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2)
    (hnn : 0 ≤ᵐ[volume] fun z : Space 6 => f (r1 z) (r2 z) (r12 z))
    (hfin : reduced (fun a b c => ENNReal.ofReal (f a b c)) ≠ ⊤) :
    Integrable fun z : Space 6 => f (r1 z) (r2 z) (r12 z) := by
  have hm : Measurable fun z : Space 6 => f (r1 z) (r2 z) (r12 z) :=
    hfm.comp (f := fun z : Space 6 => (r1 z, r2 z, r12 z)) (by unfold r1 r2 r12; fun_prop)
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal hnn]
  have h := hylleraas_integral (fun a b c => ENNReal.ofReal (f a b c)) (ENNReal.measurable_ofReal.comp hfm)
  rw [h]
  exact lt_top_iff_ne_top.mpr hfin

theorem norm_pos1_le (v : Space 6) : ‖pos1 v‖ ≤ ‖v‖ := by
  rw [← r1_eq, r1, EuclideanSpace.norm_eq, Fin.sum_univ_six]
  apply Real.sqrt_le_sqrt
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg (v 3), sq_nonneg (v 4), sq_nonneg (v 5)]

theorem norm_pos2_le (v : Space 6) : ‖pos2 v‖ ≤ ‖v‖ := by
  rw [← r2_eq, r2, EuclideanSpace.norm_eq, Fin.sum_univ_six]
  apply Real.sqrt_le_sqrt
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]

theorem pos1_sub (z w : Space 6) : pos1 z - pos1 w = pos1 (z - w) := by
  ext i; simp [pos1]

theorem pos2_sub (z w : Space 6) : pos2 z - pos2 w = pos2 (z - w) := by
  ext i; simp [pos2]

theorem rho_lipschitz : LipschitzWith 2 fun z : Space 6 => (r1 z, r2 z, r12 z) := by
  refine LipschitzWith.of_dist_le_mul fun z w => ?_
  have hd : 0 ≤ dist z w := dist_nonneg
  have e1 : dist (r1 z) (r1 w) ≤ dist z w := by
    rw [r1_eq, r1_eq, Real.dist_eq, dist_eq_norm]
    calc |‖pos1 z‖ - ‖pos1 w‖| ≤ ‖pos1 z - pos1 w‖ := abs_norm_sub_norm_le _ _
      _ = ‖pos1 (z - w)‖ := by rw [pos1_sub]
      _ ≤ ‖z - w‖ := norm_pos1_le _
  have e2 : dist (r2 z) (r2 w) ≤ dist z w := by
    rw [r2_eq, r2_eq, Real.dist_eq, dist_eq_norm]
    calc |‖pos2 z‖ - ‖pos2 w‖| ≤ ‖pos2 z - pos2 w‖ := abs_norm_sub_norm_le _ _
      _ = ‖pos2 (z - w)‖ := by rw [pos2_sub]
      _ ≤ ‖z - w‖ := norm_pos2_le _
  have e3 : dist (r12 z) (r12 w) ≤ 2 * dist z w := by
    rw [r12_eq, r12_eq, Real.dist_eq, dist_eq_norm]
    calc |‖pos1 z - pos2 z‖ - ‖pos1 w - pos2 w‖| ≤ ‖(pos1 z - pos2 z) - (pos1 w - pos2 w)‖ :=
          abs_norm_sub_norm_le _ _
      _ = ‖pos1 (z - w) - pos2 (z - w)‖ := by rw [← pos1_sub, ← pos2_sub]; congr 1; abel
      _ ≤ ‖pos1 (z - w)‖ + ‖pos2 (z - w)‖ := norm_sub_le _ _
      _ ≤ ‖z - w‖ + ‖z - w‖ := add_le_add (norm_pos1_le _) (norm_pos2_le _)
      _ = 2 * ‖z - w‖ := by ring
  rw [Prod.dist_eq, Prod.dist_eq]
  push_cast
  refine max_le (by linarith) (max_le (by linarith) e3)

theorem rho_mapsTo (ρ : ℝ) :
    MapsTo (fun z : Space 6 => (r1 z, r2 z, r12 z)) (Metric.closedBall 0 ρ)
      (Metric.closedBall (0 : ℝ × ℝ × ℝ) (2 * ρ)) := by
  intro z hz
  have h := rho_lipschitz.dist_le_mul z 0
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  rw [Metric.mem_closedBall]
  have h0 : (fun z : Space 6 => (r1 z, r2 z, r12 z)) 0 = 0 := by
    simp [r1, r2, r12]
  simp only at h0
  rw [h0] at h
  simp only [dist_zero_right] at h ⊢
  push_cast at h
  linarith

theorem Phi_lipschitz (ρ : ℝ) : ∃ L, LipschitzOnWith L Phi (Metric.closedBall 0 ρ) := by
  have hK : IsCompact (Metric.closedBall (0 : ℝ × ℝ × ℝ) (2 * ρ)) := isCompact_closedBall _ _
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    ((psi_contDiff P13 zeta13).continuous_fderiv (by norm_num)).continuousOn
  have hψ : LipschitzOnWith (Real.toNNReal C) (psi P13 zeta13) (Metric.closedBall 0 (2 * ρ)) := by
    refine (convex_closedBall _ _).lipschitzOnWith_of_nnnorm_fderiv_le
      (fun x _ => psi_differentiable P13 zeta13 x) fun x hx => ?_
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal']
    exact le_max_of_le_left (hC x hx)
  exact ⟨_, hψ.comp rho_lipschitz.lipschitzOnWith (rho_mapsTo ρ)⟩

theorem Phi_continuous : Continuous Phi :=
  (psi_contDiff P13 zeta13).continuous.comp rho_lipschitz.continuous

theorem Phi_ae_diff : ∀ᵐ z, DifferentiableAt ℝ Phi z := by
  filter_upwards [ae_pos] with z hz
  have hS : ∀ {x : ℝ}, 0 < Real.sqrt x → 0 < x := fun h => Real.sqrt_pos.mp h
  exact HylleraasKinetic.differentiableAt_phi (psi P13 zeta13) _ z (hS hz.1) (hS hz.2.1) (hS hz.2.2)
    (psi_differentiable P13 zeta13 _).hasFDerivAt

theorem Phi_zero : Phi 0 ≠ 0 := by
  simp [Phi, psi, r1, r2, r12, ev, evm, P13]

theorem int_N : Integrable fun z => Phi z ^ 2 :=
  integrable_reduced (fun a b c => psi P13 zeta13 (a, b, c) ^ 2) (psi_meas.pow_const 2)
    (ae_of_all _ fun z => sq_nonneg _)
    (by rw [reduced_eval _ (psi_meas.pow_const 2) (listN P13) zeta13_pos
      (fun a b c _ => id_N P13 zeta13 a b c) (fun a b c _ => sq_nonneg _)]; exact reduced_ne_top _)

theorem int_1 : Integrable fun z => Phi z ^ 2 * (r1 z)⁻¹ := by
  have hm : Measurable fun p : ℝ × ℝ × ℝ => psi P13 zeta13 (p.1, p.2.1, p.2.2) ^ 2 / p.1 :=
    (psi_meas.pow_const 2).div measurable_fst
  have := integrable_reduced (fun a b c => psi P13 zeta13 (a, b, c) ^ 2 / a) hm
    (ae_of_all _ fun z => div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))
    (by rw [reduced_eval _ hm (listV1 P13) zeta13_pos (fun a b c hd => id_V1 P13 zeta13 hd.1.ne' b c)
      (fun a b c hd => div_nonneg (sq_nonneg _) hd.1.le)]; exact reduced_ne_top _)
  simpa [div_eq_mul_inv] using this

theorem int_2 : Integrable fun z => Phi z ^ 2 * (r2 z)⁻¹ := by
  have hm : Measurable fun p : ℝ × ℝ × ℝ => psi P13 zeta13 (p.1, p.2.1, p.2.2) ^ 2 / p.2.1 :=
    (psi_meas.pow_const 2).div (measurable_fst.comp measurable_snd)
  have := integrable_reduced (fun a b c => psi P13 zeta13 (a, b, c) ^ 2 / b) hm
    (ae_of_all _ fun z => div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))
    (by rw [reduced_eval _ hm (listV2 P13) zeta13_pos (fun a b c hd => id_V2 P13 zeta13 a hd.2.1.ne' c)
      (fun a b c hd => div_nonneg (sq_nonneg _) hd.2.1.le)]; exact reduced_ne_top _)
  simpa [div_eq_mul_inv] using this

theorem int_12 : Integrable fun z => Phi z ^ 2 * (r12 z)⁻¹ := by
  have hm : Measurable fun p : ℝ × ℝ × ℝ => psi P13 zeta13 (p.1, p.2.1, p.2.2) ^ 2 / p.2.2 :=
    (psi_meas.pow_const 2).div (measurable_snd.comp measurable_snd)
  have := integrable_reduced (fun a b c => psi P13 zeta13 (a, b, c) ^ 2 / c) hm
    (ae_of_all _ fun z => div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))
    (by rw [reduced_eval _ hm (listVee P13) zeta13_pos (fun a b c hd => id_Vee P13 zeta13 a b hd.c_pos.ne')
      (fun a b c hd => div_nonneg (sq_nonneg _) hd.c_pos.le)]; exact reduced_ne_top _)
  simpa [div_eq_mul_inv] using this

theorem int_K : Integrable (kineticDensity Phi) := by
  have hae : (fun z => kineticDensity Phi z) =ᵐ[volume]
      fun z => kinH (psi P13 zeta13) (r1 z) (r2 z) (r12 z) := by
    filter_upwards [ae_pos] with z hz
    rw [show Phi = fun w => psi P13 zeta13 (r1 w, r2 w, r12 w) from rfl,
      HylleraasKinetic.kineticDensity_hylleraas _ (fderiv ℝ (psi P13 zeta13) (r1 z, r2 z, r12 z)) z
        hz.1 hz.2.1 hz.2.2 (psi_differentiable P13 zeta13 _).hasFDerivAt]
    rfl
  have hnn : 0 ≤ᵐ[volume] fun z => kinH (psi P13 zeta13) (r1 z) (r2 z) (r12 z) := by
    filter_upwards [hae] with z hz
    rw [← hz]; exact Finset.sum_nonneg fun i _ => sq_nonneg _
  have hint := integrable_reduced (fun a b c => kinH (psi P13 zeta13) a b c) (kinH_meas _) hnn
    (by rw [reduced_eval _ (kinH_meas _) (listK P13 zeta13) zeta13_pos
      (fun a b c hd => id_K P13 zeta13 hd.1.ne' hd.2.1.ne' hd.c_pos.ne')
      (fun a b c hd => kinH_nonneg _ hd)]; exact reduced_ne_top _)
  exact hint.congr hae.symm

theorem helium_upper (hb : BoundedBelow (heliumProblem (1 / 2) 1 2)) :
    groundEnergy (heliumProblem (1 / 2) 1 2) ≤ -(29036 / 10000) :=
  (ground_le_decaying (1 / 2) 1 2 Phi Phi_continuous Phi_ae_diff Phi_lipschitz int_K int_N int_1
    int_2 int_12 Phi_zero hb).trans rayleigh_Phi

end

end RecognitionPhysics.Derivation.Foundation.HeliumUpper
