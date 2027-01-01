import RecognitionPhysics.Derivation.Foundation.HylleraasPolyList
import RecognitionPhysics.Derivation.Foundation.HylleraasEnergy
import RecognitionPhysics.Derivation.Foundation.HylleraasIterated
import RecognitionPhysics.Derivation.Foundation.HylleraasSTU
import RecognitionPhysics.Derivation.Foundation.HeliumCutoff

namespace RecognitionPhysics.Derivation.Foundation.HylleraasTrial

open MeasureTheory Set Real Metric AtomicForms VariationalGround HylleraasPolyList HPoly
  HylleraasEnergy HylleraasSix HylleraasKinetic HylleraasOuter

def wN : HPoly := [⟨1/4, 2, 0, 1⟩, ⟨-1/4, 0, 2, 1⟩]

def w1 : HPoly := [⟨1/2, 1, 0, 1⟩, ⟨-1/2, 0, 1, 1⟩]

def w2 : HPoly := [⟨1/2, 1, 0, 1⟩, ⟨1/2, 0, 1, 1⟩]

def w12 : HPoly := [⟨1/4, 2, 0, 0⟩, ⟨-1/4, 0, 2, 0⟩]

def wK1 : HPoly := [⟨1/2, 2, 0, 1⟩, ⟨-1/2, 0, 2, 1⟩]

def wK2 : HPoly := [⟨1, 1, 0, 2⟩, ⟨-1, 1, 2, 0⟩]

def wK3 : HPoly := [⟨1, 2, 1, 0⟩, ⟨-1, 0, 1, 2⟩]

def qS (P : HPoly) (ζ : ℚ) : HPoly := ds P ++ smul (-ζ / 2) P

def kinPoly (P : HPoly) (ζ : ℚ) : HPoly :=
  mul (mul (qS P ζ) (qS P ζ)) wK1 ++ mul (mul (dt P) (dt P)) wK1 ++
    mul (mul (du P) (du P)) wK1 ++ mul (mul (qS P ζ) (du P)) wK2 ++
    mul (mul (dt P) (du P)) wK3

def kinQ (P : HPoly) (ζ : ℚ) : ℚ :=
  tri ζ (qS P ζ) (qS P ζ) wK1 + tri ζ (dt P) (dt P) wK1 + tri ζ (du P) (du P) wK1 +
    tri ζ (qS P ζ) (du P) wK2 + tri ζ (dt P) (du P) wK3

def normQ (P : HPoly) (ζ : ℚ) : ℚ := tri ζ P P wN

def energyQ (P : HPoly) (ζ : ℚ) : ℚ :=
  1/2 * kinQ P ζ - 2 * tri ζ P P w1 - 2 * tri ζ P P w2 + tri ζ P P w12

theorem kinQ_eq (P : HPoly) (ζ : ℚ) : kinQ P ζ = momQ ζ (kinPoly P ζ) := by
  simp only [kinQ, kinPoly, momQ_append, momQ_mul3]

section weights

variable {s t u : ℝ}

theorem eval_wN : eval wN s t u = (s ^ 2 - t ^ 2) * u / 4 := by
  simp only [wN, eval, evalM, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast; ring

theorem eval_w1 : eval w1 s t u = (s - t) * u / 2 := by
  simp only [w1, eval, evalM, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast; ring

theorem eval_w2 : eval w2 s t u = (s + t) * u / 2 := by
  simp only [w2, eval, evalM, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast; ring

theorem eval_w12 : eval w12 s t u = (s ^ 2 - t ^ 2) / 4 := by
  simp only [w12, eval, evalM, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast; ring

theorem eval_wK1 : eval wK1 s t u = (s ^ 2 - t ^ 2) * u / 2 := by
  simp only [wK1, eval, evalM, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast; ring

theorem eval_wK2 : eval wK2 s t u = s * (u ^ 2 - t ^ 2) := by
  simp only [wK2, eval, evalM, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast; ring

theorem eval_wK3 : eval wK3 s t u = t * (s ^ 2 - u ^ 2) := by
  simp only [wK3, eval, evalM, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast; ring

end weights

noncomputable section

def psi (P : HPoly) (ζ : ℚ) (x : ℝ × ℝ × ℝ) : ℝ :=
  exp (-((ζ : ℝ) / 2 * (x.1 + x.2.1))) * eval P (x.1 + x.2.1) (x.1 - x.2.1) x.2.2

def Phi (P : HPoly) (ζ : ℚ) (z : Space 6) : ℝ := psi P ζ (r1 z, r2 z, r12 z)

def Ef (ζ : ℚ) (a b : ℝ) : ℝ := exp (-((ζ : ℝ) / 2 * (a + b)))

def ev (X : HPoly) (a b c : ℝ) : ℝ := eval X (a + b) (a - b) c

theorem exp_split (ζ : ℚ) (a b : ℝ) : exp (-((ζ : ℝ) * (a + b))) = Ef ζ a b * Ef ζ a b := by
  rw [Ef, ← Real.exp_add]; ring_nf

variable (P : HPoly) (ζ : ℚ)

theorem psi_apply (a b c : ℝ) : psi P ζ (a, b, c) = Ef ζ a b * ev P a b c := rfl

theorem hasFDerivAt_psi (x : ℝ × ℝ × ℝ) :
    ∃ D : ℝ × ℝ × ℝ →L[ℝ] ℝ, HasFDerivAt (psi P ζ) D x ∧ ∀ v : ℝ × ℝ × ℝ,
      D v = Ef ζ x.1 x.2.1 * (ev (qS P ζ) x.1 x.2.1 x.2.2 * (v.1 + v.2.1) +
        ev (dt P) x.1 x.2.1 x.2.2 * (v.1 - v.2.1) + ev (du P) x.1 x.2.1 x.2.2 * v.2.2) := by
  have h1 : HasFDerivAt (fun y : ℝ × ℝ × ℝ => y.1) (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) x :=
    hasFDerivAt_fst
  have h2 : HasFDerivAt (fun y : ℝ × ℝ × ℝ => y.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) x :=
    hasFDerivAt_snd.fst
  have h3 : HasFDerivAt (fun y : ℝ × ℝ × ℝ => y.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) x :=
    hasFDerivAt_snd.snd
  have hS := h1.add h2
  have hT := h1.sub h2
  have hE := ((hS.const_mul ((ζ : ℝ) / 2)).neg).exp
  have hP := hasFDerivAt_eval P hS hT h3
  refine ⟨_, hE.mul hP, fun v => ?_⟩
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.neg_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_comp', Function.comp_apply,
    smul_eq_mul, Ef, ev, qS, eval_append, eval_smul]
  push_cast
  ring

theorem differentiable_psi : Differentiable ℝ (psi P ζ) := fun x =>
  (hasFDerivAt_psi P ζ x).choose_spec.1.differentiableAt

theorem fderiv_psi (x v : ℝ × ℝ × ℝ) :
    fderiv ℝ (psi P ζ) x v = Ef ζ x.1 x.2.1 * (ev (qS P ζ) x.1 x.2.1 x.2.2 * (v.1 + v.2.1) +
      ev (dt P) x.1 x.2.1 x.2.2 * (v.1 - v.2.1) + ev (du P) x.1 x.2.1 x.2.2 * v.2.2) := by
  obtain ⟨D, hD, hv⟩ := hasFDerivAt_psi P ζ x
  rw [hD.fderiv, hv]

theorem contDiff_psi : ContDiff ℝ 1 (psi P ζ) := by
  unfold psi
  exact (by fun_prop : ContDiff ℝ 1 fun x : ℝ × ℝ × ℝ => exp (-((ζ : ℝ) / 2 * (x.1 + x.2.1)))).mul
    (contDiff_eval P (by fun_prop) (by fun_prop) (by fun_prop))

theorem kinH_psi (a b c : ℝ) :
    kinH (psi P ζ) a b c =
      (Ef ζ a b * (ev (qS P ζ) a b c + ev (dt P) a b c)) ^ 2 +
        (Ef ζ a b * (ev (qS P ζ) a b c - ev (dt P) a b c)) ^ 2 +
        2 * (Ef ζ a b * ev (du P) a b c) ^ 2 +
        Ef ζ a b * (ev (qS P ζ) a b c + ev (dt P) a b c) * (Ef ζ a b * ev (du P) a b c) *
          (a ^ 2 - b ^ 2 + c ^ 2) / (a * c) +
        Ef ζ a b * (ev (qS P ζ) a b c - ev (dt P) a b c) * (Ef ζ a b * ev (du P) a b c) *
          (b ^ 2 - a ^ 2 + c ^ 2) / (b * c) := by
  simp only [kinH, fderiv_psi]
  ring

theorem kin_form_nonneg (x y w a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc1 : |a - b| < c)
    (hc2 : c < a + b) :
    0 ≤ x ^ 2 + y ^ 2 + 2 * w ^ 2 + x * w * (a ^ 2 - b ^ 2 + c ^ 2) / (a * c) +
      y * w * (b ^ 2 - a ^ 2 + c ^ 2) / (b * c) := by
  obtain ⟨h1, h2⟩ := abs_lt.mp hc1
  have hc : 0 < c := lt_of_le_of_lt (abs_nonneg _) hc1
  have f1 : 0 < b - a + c := by linarith
  have f2 : 0 < b + a - c := by linarith
  have f3 : 0 < a + c - b := by linarith
  have f4 : 0 < a + b + c := by linarith
  have hk1 : ((a ^ 2 - b ^ 2 + c ^ 2) / (2 * a * c)) ^ 2 ≤ 1 := by
    rw [div_pow, div_le_one (by positivity)]
    have key : (2 * a * c) ^ 2 - (a ^ 2 - b ^ 2 + c ^ 2) ^ 2 =
        (b - a + c) * (b + a - c) * (a + c - b) * (a + b + c) := by ring
    have := mul_pos (mul_pos (mul_pos f1 f2) f3) f4
    linarith
  have hk2 : ((b ^ 2 - a ^ 2 + c ^ 2) / (2 * b * c)) ^ 2 ≤ 1 := by
    rw [div_pow, div_le_one (by positivity)]
    have key : (2 * b * c) ^ 2 - (b ^ 2 - a ^ 2 + c ^ 2) ^ 2 =
        (b - a + c) * (b + a - c) * (a + c - b) * (a + b + c) := by ring
    have := mul_pos (mul_pos (mul_pos f1 f2) f3) f4
    linarith
  have e : x ^ 2 + y ^ 2 + 2 * w ^ 2 + x * w * (a ^ 2 - b ^ 2 + c ^ 2) / (a * c) +
      y * w * (b ^ 2 - a ^ 2 + c ^ 2) / (b * c) =
      (x + (a ^ 2 - b ^ 2 + c ^ 2) / (2 * a * c) * w) ^ 2 +
        (1 - ((a ^ 2 - b ^ 2 + c ^ 2) / (2 * a * c)) ^ 2) * w ^ 2 +
        (y + (b ^ 2 - a ^ 2 + c ^ 2) / (2 * b * c) * w) ^ 2 +
        (1 - ((b ^ 2 - a ^ 2 + c ^ 2) / (2 * b * c)) ^ 2) * w ^ 2 := by
    field_simp
    ring
  rw [e]
  exact add_nonneg (add_nonneg (add_nonneg (sq_nonneg _)
    (mul_nonneg (sub_nonneg.mpr hk1) (sq_nonneg w))) (sq_nonneg _))
    (mul_nonneg (sub_nonneg.mpr hk2) (sq_nonneg w))

theorem kinH_nonneg (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc1 : |a - b| < c)
    (hc2 : c < a + b) : 0 ≤ kinH (psi P ζ) a b c := by
  rw [kinH_psi]
  exact kin_form_nonneg _ _ _ a b c ha hb hc1 hc2

theorem kin_identity (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    a * b * c * kinH (psi P ζ) a b c =
      eval (kinPoly P ζ) (a + b) (a - b) c * exp (-((ζ : ℝ) * (a + b))) := by
  rw [kinH_psi, exp_split]
  simp only [kinPoly, eval_append, eval_mul, eval_wK1, eval_wK2, eval_wK3, ev]
  field_simp
  ring

theorem measurable_kinH : Measurable fun p : ℝ × ℝ × ℝ => kinH (psi P ζ) p.1 p.2.1 p.2.2 := by
  have mE : Measurable fun p : ℝ × ℝ × ℝ => Ef ζ p.1 p.2.1 := by unfold Ef; fun_prop
  have mv : ∀ X : HPoly, Measurable fun p : ℝ × ℝ × ℝ => ev X p.1 p.2.1 p.2.2 := fun X => by
    show Measurable fun p : ℝ × ℝ × ℝ => eval X (p.1 + p.2.1) (p.1 - p.2.1) p.2.2
    exact (continuous_eval X (f := fun p : ℝ × ℝ × ℝ => p.1 + p.2.1)
      (g := fun p : ℝ × ℝ × ℝ => p.1 - p.2.1) (h := fun p : ℝ × ℝ × ℝ => p.2.2)
      (by fun_prop) (by fun_prop) (by fun_prop)).measurable
  have mQ := mv (qS P ζ)
  have mT := mv (dt P)
  have mU := mv (du P)
  have m1 : Measurable fun p : ℝ × ℝ × ℝ => p.1 ^ 2 - p.2.1 ^ 2 + p.2.2 ^ 2 := by fun_prop
  have m2 : Measurable fun p : ℝ × ℝ × ℝ => p.2.1 ^ 2 - p.1 ^ 2 + p.2.2 ^ 2 := by fun_prop
  have m3 : Measurable fun p : ℝ × ℝ × ℝ => p.1 * p.2.2 := by fun_prop
  have m4 : Measurable fun p : ℝ × ℝ × ℝ => p.2.1 * p.2.2 := by fun_prop
  simp only [kinH_psi]
  exact (((((mE.mul (mQ.add mT)).pow_const 2).add ((mE.mul (mQ.sub mT)).pow_const 2)).add
    (((mE.mul mU).pow_const 2).const_mul 2)).add
    ((((mE.mul (mQ.add mT)).mul (mE.mul mU)).mul m1).div m3)).add
    ((((mE.mul (mQ.sub mT)).mul (mE.mul mU)).mul m2).div m4)

def Kc : ℝ := (C₃ * ENNReal.ofReal (2 * π)).toReal / 2

theorem C₃_ne : C₃ ≠ 0 ∧ C₃ ≠ ⊤ := by
  unfold C₃
  simp only [Measure.toSphere_apply_univ, finrank_space3]
  refine ⟨mul_ne_zero (by norm_num) (measure_ball_pos _ _ one_pos).ne', ?_⟩
  exact ENNReal.mul_ne_top (by simp) measure_ball_lt_top.ne

theorem K0_ne : C₃ * ENNReal.ofReal (2 * π) ≠ 0 ∧ C₃ * ENNReal.ofReal (2 * π) ≠ ⊤ :=
  ⟨mul_ne_zero C₃_ne.1 (ENNReal.ofReal_pos.mpr (by positivity)).ne',
    ENNReal.mul_ne_top C₃_ne.2 ENNReal.ofReal_ne_top⟩

theorem Kc_pos : 0 < Kc := by
  unfold Kc
  exact div_pos (ENNReal.toReal_pos K0_ne.1 K0_ne.2) two_pos

theorem poly_nonneg (F : ℝ → ℝ → ℝ → ℝ) (W : HPoly)
    (hid : ∀ a b c, 0 < a → 0 < b → 0 < c →
      a * b * c * F a b c = eval W (a + b) (a - b) c * exp (-((ζ : ℝ) * (a + b))))
    (hnn : ∀ a b c, 0 < a → 0 < b → |a - b| < c → c < a + b → 0 ≤ F a b c) :
    ∀ s u t, 0 < u → u < s → -u < t → t < u → 0 ≤ eval W s t u * exp (-((ζ : ℝ) * s)) := by
  intro s u t h1 h2 h3 h4
  have ha : 0 < (s + t) / 2 := by linarith
  have hb : 0 < (s - t) / 2 := by linarith
  have hid' := hid _ _ _ ha hb h1
  rw [show (s + t) / 2 + (s - t) / 2 = s by ring, show (s + t) / 2 - (s - t) / 2 = t by ring]
    at hid'
  rw [← hid']
  have habs : |(s + t) / 2 - (s - t) / 2| < u := by
    rw [show (s + t) / 2 - (s - t) / 2 = t by ring]; exact abs_lt.mpr ⟨h3, h4⟩
  have hlt : u < (s + t) / 2 + (s - t) / 2 := by linarith
  exact mul_nonneg (mul_pos (mul_pos ha hb) h1).le (hnn _ _ _ ha hb habs hlt)

theorem reduced_poly (F : ℝ → ℝ → ℝ → ℝ) (W : HPoly) (hζ : 0 < ζ)
    (hF : Measurable fun p : ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2)
    (hid : ∀ a b c, 0 < a → 0 < b → 0 < c →
      a * b * c * F a b c = eval W (a + b) (a - b) c * exp (-((ζ : ℝ) * (a + b))))
    (hnn : ∀ a b c, 0 < a → 0 < b → |a - b| < c → c < a + b → 0 ≤ F a b c) :
    reduced (fun a b c => ENNReal.ofReal (F a b c)) =
      C₃ * ENNReal.ofReal (2 * π) * (ENNReal.ofReal (1 / 2) * ENNReal.ofReal (momQ ζ W : ℝ)) := by
  have hF' : Measurable fun p : ℝ × ℝ × ℝ => ENNReal.ofReal (F p.1 p.2.1 p.2.2) :=
    ENNReal.measurable_ofReal.comp hF
  rw [HylleraasIterated.reduced_iterated _ hF']
  congr 1
  have step1 : (∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal a *
      ∫⁻ b in Ioi (0 : ℝ), ∫⁻ c in Ioo |a - b| (a + b),
        ENNReal.ofReal (b * c) * ENNReal.ofReal (F a b c)) =
      ∫⁻ a in Ioi (0 : ℝ), ∫⁻ b in Ioi (0 : ℝ), ∫⁻ c in Ioo |a - b| (a + b),
        ENNReal.ofReal a * (ENNReal.ofReal (b * c) * ENNReal.ofReal (F a b c)) := by
    refine lintegral_congr fun a => ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun b => ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hG : Measurable fun p : ℝ × ℝ × ℝ =>
      ENNReal.ofReal p.1 * (ENNReal.ofReal (p.2.1 * p.2.2) * ENNReal.ofReal (F p.1 p.2.1 p.2.2)) :=
    (ENNReal.measurable_ofReal.comp measurable_fst).mul
      ((ENNReal.measurable_ofReal.comp (measurable_snd.fst.mul measurable_snd.snd)).mul hF')
  rw [step1, HylleraasSTU.domain_stu (fun a b c =>
    ENNReal.ofReal a * (ENNReal.ofReal (b * c) * ENNReal.ofReal (F a b c))) hG]
  congr 1
  rw [← lintegral_list W hζ (poly_nonneg ζ F W hid hnn)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
  refine setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
  refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  have ha : 0 < (s + t) / 2 := by linarith [hu.1, hu.2, ht.1]
  have hb : 0 < (s - t) / 2 := by linarith [hu.2, ht.2]
  have hid' := hid _ _ _ ha hb hu.1
  rw [show (s + t) / 2 + (s - t) / 2 = s by ring, show (s + t) / 2 - (s - t) / 2 = t by ring]
    at hid'
  rw [← ENNReal.ofReal_mul (mul_pos hb hu.1).le, ← ENNReal.ofReal_mul ha.le, ← hid']
  congr 1
  ring

theorem integ_poly (f : ℝ → ℝ → ℝ → ℝ) (W : HPoly) (hζ : 0 < ζ)
    (hf : Measurable fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2)
    (hid : ∀ a b c, 0 < a → 0 < b → 0 < c →
      a * b * c * f a b c = eval W (a + b) (a - b) c * exp (-((ζ : ℝ) * (a + b))))
    (hnn : ∀ a b c, 0 < a → 0 < b → |a - b| < c → c < a + b → 0 ≤ f a b c)
    (hnnz : ∀ z : Space 6, 0 ≤ f (r1 z) (r2 z) (r12 z)) :
    integ (fun z => f (r1 z) (r2 z) (r12 z)) = Kc * momQ ζ W := by
  rw [integ_reduced f hf hnnz, reduced_poly ζ f W hζ hf hid hnn, ENNReal.toReal_mul,
    ENNReal.toReal_mul (a := ENNReal.ofReal (1 / 2)),
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ENNReal.toReal_ofReal (momQ_nonneg W hζ (poly_nonneg ζ f W hid hnn)), Kc]
  ring

theorem lintegral_lt_top (f : ℝ → ℝ → ℝ → ℝ) (W : HPoly) (hζ : 0 < ζ)
    (hf : Measurable fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2)
    (hid : ∀ a b c, 0 < a → 0 < b → 0 < c →
      a * b * c * f a b c = eval W (a + b) (a - b) c * exp (-((ζ : ℝ) * (a + b))))
    (hnn : ∀ a b c, 0 < a → 0 < b → |a - b| < c → c < a + b → 0 ≤ f a b c) :
    ∫⁻ z : Space 6, ENNReal.ofReal (f (r1 z) (r2 z) (r12 z)) < ⊤ := by
  refine lt_of_eq_of_lt (hylleraas_integral (fun a b c => ENNReal.ofReal (f a b c))
    (ENNReal.measurable_ofReal.comp hf)) ?_
  show reduced (fun a b c => ENNReal.ofReal (f a b c)) < ⊤
  rw [reduced_poly ζ f W hζ hf hid hnn]
  exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr K0_ne.2)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)

theorem integrable_poly (f : ℝ → ℝ → ℝ → ℝ) (W : HPoly) (hζ : 0 < ζ)
    (hf : Measurable fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2)
    (hid : ∀ a b c, 0 < a → 0 < b → 0 < c →
      a * b * c * f a b c = eval W (a + b) (a - b) c * exp (-((ζ : ℝ) * (a + b))))
    (hnn : ∀ a b c, 0 < a → 0 < b → |a - b| < c → c < a + b → 0 ≤ f a b c)
    (hnnz : ∀ z : Space 6, 0 ≤ f (r1 z) (r2 z) (r12 z)) :
    Integrable fun z : Space 6 => f (r1 z) (r2 z) (r12 z) := by
  have hmeas : Measurable fun z : Space 6 => f (r1 z) (r2 z) (r12 z) :=
    hf.comp (f := fun z : Space 6 => (r1 z, r2 z, r12 z)) (by unfold r1 r2 r12; fun_prop)
  exact ⟨hmeas.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
    (Filter.Eventually.of_forall hnnz)).mpr (lintegral_lt_top ζ f W hζ hf hid hnn)⟩

theorem measurable_psi2 : Measurable fun p : ℝ × ℝ × ℝ => psi P ζ (p.1, p.2.1, p.2.2) ^ 2 :=
  (contDiff_psi P ζ).continuous.measurable.pow_const 2

theorem id_N (a b c : ℝ) (_ : 0 < a) (_ : 0 < b) (_ : 0 < c) :
    a * b * c * psi P ζ (a, b, c) ^ 2 =
      eval (mul (mul P P) wN) (a + b) (a - b) c * exp (-((ζ : ℝ) * (a + b))) := by
  rw [psi_apply, exp_split, eval_mul, eval_mul, eval_wN, ev]
  ring

theorem id_1 (a b c : ℝ) (ha : 0 < a) (_ : 0 < b) (_ : 0 < c) :
    a * b * c * (psi P ζ (a, b, c) ^ 2 / a) =
      eval (mul (mul P P) w1) (a + b) (a - b) c * exp (-((ζ : ℝ) * (a + b))) := by
  rw [psi_apply, exp_split, eval_mul, eval_mul, eval_w1, ev]
  field_simp
  ring

theorem id_2 (a b c : ℝ) (_ : 0 < a) (hb : 0 < b) (_ : 0 < c) :
    a * b * c * (psi P ζ (a, b, c) ^ 2 / b) =
      eval (mul (mul P P) w2) (a + b) (a - b) c * exp (-((ζ : ℝ) * (a + b))) := by
  rw [psi_apply, exp_split, eval_mul, eval_mul, eval_w2, ev]
  field_simp
  ring

theorem id_12 (a b c : ℝ) (_ : 0 < a) (_ : 0 < b) (hc : 0 < c) :
    a * b * c * (psi P ζ (a, b, c) ^ 2 / c) =
      eval (mul (mul P P) w12) (a + b) (a - b) c * exp (-((ζ : ℝ) * (a + b))) := by
  rw [psi_apply, exp_split, eval_mul, eval_mul, eval_w12, ev]
  field_simp
  ring

theorem integ_N (hζ : 0 < ζ) : integ (fun z => Phi P ζ z ^ 2) = Kc * tri ζ P P wN := by
  rw [← momQ_mul3]
  exact integ_poly ζ (fun a b c => psi P ζ (a, b, c) ^ 2) _ hζ (measurable_psi2 P ζ)
    (id_N P ζ) (fun _ _ _ _ _ _ _ => sq_nonneg _) (fun _ => sq_nonneg _)

theorem integ_1 (hζ : 0 < ζ) : integ (fun z => Phi P ζ z ^ 2 / r1 z) = Kc * tri ζ P P w1 := by
  rw [← momQ_mul3]
  exact integ_poly ζ (fun a b c => psi P ζ (a, b, c) ^ 2 / a) _ hζ
    ((measurable_psi2 P ζ).div measurable_fst) (id_1 P ζ)
    (fun _ _ _ ha _ _ _ => div_nonneg (sq_nonneg _) ha.le)
    (fun _ => div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))

theorem integ_2 (hζ : 0 < ζ) : integ (fun z => Phi P ζ z ^ 2 / r2 z) = Kc * tri ζ P P w2 := by
  rw [← momQ_mul3]
  exact integ_poly ζ (fun a b c => psi P ζ (a, b, c) ^ 2 / b) _ hζ
    ((measurable_psi2 P ζ).div measurable_snd.fst) (id_2 P ζ)
    (fun _ _ _ _ hb _ _ => div_nonneg (sq_nonneg _) hb.le)
    (fun _ => div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))

theorem integ_12 (hζ : 0 < ζ) :
    integ (fun z => Phi P ζ z ^ 2 / r12 z) = Kc * tri ζ P P w12 := by
  rw [← momQ_mul3]
  exact integ_poly ζ (fun a b c => psi P ζ (a, b, c) ^ 2 / c) _ hζ
    ((measurable_psi2 P ζ).div measurable_snd.snd) (id_12 P ζ)
    (fun _ _ _ _ _ hc _ => div_nonneg (sq_nonneg _) (lt_of_le_of_lt (abs_nonneg _) hc).le)
    (fun _ => div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))

theorem integrable_N (hζ : 0 < ζ) : Integrable fun z => Phi P ζ z ^ 2 :=
  integrable_poly ζ (fun a b c => psi P ζ (a, b, c) ^ 2) _ hζ (measurable_psi2 P ζ)
    (id_N P ζ) (fun _ _ _ _ _ _ _ => sq_nonneg _) (fun _ => sq_nonneg _)

theorem integrable_1 (hζ : 0 < ζ) : Integrable fun z => Phi P ζ z ^ 2 * (r1 z)⁻¹ := by
  have h := integrable_poly ζ (fun a b c => psi P ζ (a, b, c) ^ 2 / a) _ hζ
    ((measurable_psi2 P ζ).div measurable_fst) (id_1 P ζ)
    (fun _ _ _ ha _ _ _ => div_nonneg (sq_nonneg _) ha.le)
    (fun _ => div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))
  simp only [div_eq_mul_inv] at h
  exact h

theorem integrable_2 (hζ : 0 < ζ) : Integrable fun z => Phi P ζ z ^ 2 * (r2 z)⁻¹ := by
  have h := integrable_poly ζ (fun a b c => psi P ζ (a, b, c) ^ 2 / b) _ hζ
    ((measurable_psi2 P ζ).div measurable_snd.fst) (id_2 P ζ)
    (fun _ _ _ _ hb _ _ => div_nonneg (sq_nonneg _) hb.le)
    (fun _ => div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))
  simp only [div_eq_mul_inv] at h
  exact h

theorem integrable_12 (hζ : 0 < ζ) : Integrable fun z => Phi P ζ z ^ 2 * (r12 z)⁻¹ := by
  have h := integrable_poly ζ (fun a b c => psi P ζ (a, b, c) ^ 2 / c) _ hζ
    ((measurable_psi2 P ζ).div measurable_snd.snd) (id_12 P ζ)
    (fun _ _ _ _ _ hc _ => div_nonneg (sq_nonneg _) (lt_of_le_of_lt (abs_nonneg _) hc).le)
    (fun _ => div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))
  simp only [div_eq_mul_inv] at h
  exact h

theorem kin_ae : kineticDensity (Phi P ζ) =ᵐ[volume]
    fun z => kinH (psi P ζ) (r1 z) (r2 z) (r12 z) := by
  filter_upwards [ae_pos] with z hz
  exact kineticDensity_hylleraas (psi P ζ) _ z hz.1 hz.2.1 hz.2.2
    ((differentiable_psi P ζ) _).hasFDerivAt

theorem integ_kin (hζ : 0 < ζ) : integ (kineticDensity (Phi P ζ)) = Kc * kinQ P ζ := by
  have h := kinetic_reduced (psi P ζ) (differentiable_psi P ζ) (measurable_kinH P ζ)
  change integ (kineticDensity fun w => psi P ζ (r1 w, r2 w, r12 w)) = _
  rw [h, reduced_poly ζ (fun a b c => kinH (psi P ζ) a b c) (kinPoly P ζ) hζ
      (measurable_kinH P ζ) (kin_identity P ζ) (kinH_nonneg P ζ),
    ENNReal.toReal_mul, ENNReal.toReal_mul (a := ENNReal.ofReal (1 / 2)),
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ENNReal.toReal_ofReal (momQ_nonneg _ hζ
      (poly_nonneg ζ _ _ (kin_identity P ζ) (kinH_nonneg P ζ))), kinQ_eq, Kc]
  ring

theorem integrable_kin (hζ : 0 < ζ) : Integrable (kineticDensity (Phi P ζ)) := by
  have hmeas : Measurable (kineticDensity (Phi P ζ)) := by
    unfold kineticDensity
    exact Finset.measurable_sum _ fun i _ => (measurable_fderiv_apply_const ℝ _ _).pow_const 2
  refine ⟨hmeas.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
    (Filter.Eventually.of_forall fun z => Finset.sum_nonneg fun i _ => sq_nonneg _)).mpr ?_⟩
  have hae : (fun z => ENNReal.ofReal (kineticDensity (Phi P ζ) z)) =ᵐ[volume]
      fun z => ENNReal.ofReal (kinH (psi P ζ) (r1 z) (r2 z) (r12 z)) := by
    filter_upwards [kin_ae P ζ] with z hz
    rw [hz]
  show ∫⁻ z, ENNReal.ofReal (kineticDensity (Phi P ζ) z) < ⊤
  rw [lintegral_congr_ae hae]
  exact lintegral_lt_top ζ (fun a b c => kinH (psi P ζ) a b c) (kinPoly P ζ) hζ
    (measurable_kinH P ζ) (kin_identity P ζ) (kinH_nonneg P ζ)

theorem continuous_R : Continuous fun z : Space 6 => (r1 z, r2 z, r12 z) := by
  unfold r1 r2 r12; fun_prop

theorem continuous_Phi : Continuous (Phi P ζ) :=
  (contDiff_psi P ζ).continuous.comp continuous_R

theorem ae_diff_Phi : ∀ᵐ z : Space 6, DifferentiableAt ℝ (Phi P ζ) z := by
  filter_upwards [ae_pos] with z hz
  exact differentiableAt_phi (psi P ζ) _ z (Real.sqrt_pos.mp hz.1) (Real.sqrt_pos.mp hz.2.1)
    (Real.sqrt_pos.mp hz.2.2) ((differentiable_psi P ζ) _).hasFDerivAt

theorem pos1_sub (z w : Space 6) : pos1 z - pos1 w = pos1 (z - w) := by
  ext i; simp [pos1]

theorem pos2_sub (z w : Space 6) : pos2 z - pos2 w = pos2 (z - w) := by
  ext i; simp [pos2]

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

theorem r1_lip (z w : Space 6) : |r1 z - r1 w| ≤ ‖z - w‖ := by
  rw [r1_eq, r1_eq]
  exact (abs_norm_sub_norm_le _ _).trans (by rw [pos1_sub]; exact norm_pos1_le _)

theorem r2_lip (z w : Space 6) : |r2 z - r2 w| ≤ ‖z - w‖ := by
  rw [r2_eq, r2_eq]
  exact (abs_norm_sub_norm_le _ _).trans (by rw [pos2_sub]; exact norm_pos2_le _)

theorem r12_lip (z w : Space 6) : |r12 z - r12 w| ≤ 2 * ‖z - w‖ := by
  rw [r12_eq, r12_eq]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  have e : pos1 z - pos2 z - (pos1 w - pos2 w) = pos1 (z - w) - pos2 (z - w) := by
    rw [← pos1_sub, ← pos2_sub]; abel
  rw [e]
  exact (norm_sub_le _ _).trans (by linarith [norm_pos1_le (z - w), norm_pos2_le (z - w)])

theorem lipschitz_R : LipschitzWith 2 fun z : Space 6 => (r1 z, r2 z, r12 z) := by
  refine LipschitzWith.of_dist_le_mul fun z w => ?_
  rw [Prod.dist_eq, Prod.dist_eq, dist_eq_norm z w]
  simp only [Real.dist_eq]
  push_cast
  have h0 := norm_nonneg (z - w)
  refine max_le ?_ (max_le ?_ ?_)
  · linarith [r1_lip z w]
  · linarith [r2_lip z w]
  · exact r12_lip z w

theorem lipschitzOn_Phi (ρ : ℝ) : ∃ L, LipschitzOnWith L (Phi P ζ) (closedBall 0 ρ) := by
  obtain ⟨K, hK⟩ := ((contDiff_psi P ζ).locallyLipschitz.locallyLipschitzOn
    (s := closedBall (0 : ℝ × ℝ × ℝ) (2 * ρ))).exists_lipschitzOnWith_of_compact
    (isCompact_closedBall _ _)
  refine ⟨K * 2, hK.comp lipschitz_R.lipschitzOnWith fun z hz => ?_⟩
  rw [mem_closedBall, dist_zero_right] at hz ⊢
  have h := lipschitz_R.dist_le_mul z 0
  have h0 : (r1 0, r2 0, r12 0) = (0 : ℝ × ℝ × ℝ) := by simp [r1, r2, r12]
  rw [h0, dist_zero_right, dist_zero_right] at h
  push_cast at h
  linarith

theorem Phi_zero : Phi P ζ 0 = (constQ P : ℝ) := by
  have h0 : (r1 0, r2 0, r12 0) = ((0 : ℝ), (0 : ℝ), (0 : ℝ)) := by simp [r1, r2, r12]
  rw [Phi, h0, psi_apply, Ef, ev]
  simp [eval_zero]

theorem energy_eq (hζ : 0 < ζ) :
    heliumEnergy (1 / 2) 1 2 (Phi P ζ) = Kc * energyQ P ζ := by
  unfold heliumEnergy
  rw [integ_kin P ζ hζ, integ_1 P ζ hζ, integ_2 P ζ hζ, integ_12 P ζ hζ, energyQ]
  push_cast
  ring

theorem normSq_eq (hζ : 0 < ζ) : normSq (Phi P ζ) = Kc * normQ P ζ := by
  unfold normSq
  rw [integ_N P ζ hζ, normQ]

theorem ground_le_trial (hζ : 0 < ζ) (h0 : constQ P ≠ 0)
    (hb : BoundedBelow (heliumProblem (1 / 2) 1 2)) :
    groundEnergy (heliumProblem (1 / 2) 1 2) ≤ ((energyQ P ζ / normQ P ζ : ℚ) : ℝ) := by
  have hz0 : Phi P ζ 0 ≠ 0 := by rw [Phi_zero]; exact_mod_cast h0
  have hle := HeliumCutoff.ground_le_decaying (1 / 2) 1 2 (Phi P ζ) (continuous_Phi P ζ)
    (ae_diff_Phi P ζ) (lipschitzOn_Phi P ζ) (integrable_kin P ζ hζ) (integrable_N P ζ hζ)
    (integrable_1 P ζ hζ) (integrable_2 P ζ hζ) (integrable_12 P ζ hζ) hz0 hb
  rw [energy_eq P ζ hζ, normSq_eq P ζ hζ, mul_div_mul_left _ _ Kc_pos.ne'] at hle
  push_cast
  exact hle

end

end RecognitionPhysics.Derivation.Foundation.HylleraasTrial
