import RecognitionPhysics.Derivation.Foundation.HeliumTrial13
import RecognitionPhysics.Derivation.Foundation.HylleraasEnergy

namespace RecognitionPhysics.Derivation.Foundation.HeliumTrialGlue

open HylleraasPolyAlg HeliumTrial13 HylleraasEnergy Real

noncomputable section

def psi (P : PolyL) (ζ : ℚ) (q : ℝ × ℝ × ℝ) : ℝ :=
  exp (-((ζ : ℝ) / 2) * (q.1 + q.2.1)) * ev P (q.1 + q.2.1) (q.1 - q.2.1) q.2.2

theorem hasDerivAt_ev_diag (p : PolyL) (s t u : ℝ) :
    HasDerivAt (fun x => ev p (s + x) (t + x) u) (ev (dS p) s t u + ev (dT p) s t u) 0 := by
  induction p with
  | nil => simpa [ev, dS, dT] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  | cons m p ih =>
    have hm : HasDerivAt (fun x => evm m (s + x) (t + x) u)
        (evm (m.1 * m.2.1, m.2.1 - 1, m.2.2.1, m.2.2.2) s t u +
          evm (m.1 * m.2.2.1, m.2.1, m.2.2.1 - 1, m.2.2.2) s t u) 0 := by
      have h1 : HasDerivAt (fun x : ℝ => s + x) 1 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_add s
      have h2 : HasDerivAt (fun x : ℝ => t + x) 1 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_add t
      have hA := (h1.pow m.2.1)
      have hB := (h2.pow m.2.2.1)
      have := ((hA.mul hB).const_mul (m.1 : ℝ)).mul_const (u ^ m.2.2.2)
      have hf : (fun x => evm m (s + x) (t + x) u) =
          fun x => (m.1 : ℝ) * ((s + x) ^ m.2.1 * (t + x) ^ m.2.2.1) * u ^ m.2.2.2 := by
        funext x; simp only [evm]; ring
      rw [hf]
      convert this using 1
      simp only [evm, add_zero, Pi.pow_apply]
      push_cast
      ring
    have e1 : (fun x => ev (m :: p) (s + x) (t + x) u) =
        fun x => evm m (s + x) (t + x) u + ev p (s + x) (t + x) u := by
      funext x; exact ev_cons m p _ _ _
    have e2 : ev (dS (m :: p)) s t u + ev (dT (m :: p)) s t u =
        (evm (m.1 * m.2.1, m.2.1 - 1, m.2.2.1, m.2.2.2) s t u +
          evm (m.1 * m.2.2.1, m.2.1, m.2.2.1 - 1, m.2.2.2) s t u) +
        (ev (dS p) s t u + ev (dT p) s t u) := by
      simp only [dS, dT, List.map_cons, ev_cons]; ring
    rw [e1, e2]; exact hm.add ih

theorem hasDerivAt_ev_anti (p : PolyL) (s t u : ℝ) :
    HasDerivAt (fun x => ev p (s + x) (t - x) u) (ev (dS p) s t u - ev (dT p) s t u) 0 := by
  induction p with
  | nil => simpa [ev, dS, dT] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  | cons m p ih =>
    have hm : HasDerivAt (fun x => evm m (s + x) (t - x) u)
        (evm (m.1 * m.2.1, m.2.1 - 1, m.2.2.1, m.2.2.2) s t u -
          evm (m.1 * m.2.2.1, m.2.1, m.2.2.1 - 1, m.2.2.2) s t u) 0 := by
      have h1 : HasDerivAt (fun x : ℝ => s + x) 1 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_add s
      have h2 : HasDerivAt (fun x : ℝ => t - x) (-1) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_sub t
      have := (((h1.pow m.2.1).mul (h2.pow m.2.2.1)).const_mul (m.1 : ℝ)).mul_const (u ^ m.2.2.2)
      have hf : (fun x => evm m (s + x) (t - x) u) =
          fun x => (m.1 : ℝ) * ((s + x) ^ m.2.1 * (t - x) ^ m.2.2.1) * u ^ m.2.2.2 := by
        funext x; simp only [evm]; ring
      rw [hf]
      convert this using 1
      simp only [evm, add_zero, sub_zero, Pi.pow_apply]
      push_cast
      ring
    have e1 : (fun x => ev (m :: p) (s + x) (t - x) u) =
        fun x => evm m (s + x) (t - x) u + ev p (s + x) (t - x) u := by
      funext x; exact ev_cons m p _ _ _
    have e2 : ev (dS (m :: p)) s t u - ev (dT (m :: p)) s t u =
        (evm (m.1 * m.2.1, m.2.1 - 1, m.2.2.1, m.2.2.2) s t u -
          evm (m.1 * m.2.2.1, m.2.1, m.2.2.1 - 1, m.2.2.2) s t u) +
        (ev (dS p) s t u - ev (dT p) s t u) := by
      simp only [dS, dT, List.map_cons, ev_cons]; ring
    rw [e1, e2]; exact hm.add ih

theorem differentiable_ev_lin (p : PolyL) :
    Differentiable ℝ fun q : ℝ × ℝ × ℝ => ev p (q.1 + q.2.1) (q.1 - q.2.1) q.2.2 := by
  induction p with
  | nil => simpa [ev] using differentiable_const (0 : ℝ)
  | cons m p ih =>
    have : (fun q : ℝ × ℝ × ℝ => ev (m :: p) (q.1 + q.2.1) (q.1 - q.2.1) q.2.2) =
        fun q => evm m (q.1 + q.2.1) (q.1 - q.2.1) q.2.2 + ev p (q.1 + q.2.1) (q.1 - q.2.1) q.2.2 := by
      funext q; exact ev_cons m p _ _ _
    rw [this]
    exact (by unfold evm; fun_prop :
      Differentiable ℝ fun q : ℝ × ℝ × ℝ => evm m (q.1 + q.2.1) (q.1 - q.2.1) q.2.2).add ih

theorem contDiff_ev_lin (p : PolyL) :
    ContDiff ℝ 1 fun q : ℝ × ℝ × ℝ => ev p (q.1 + q.2.1) (q.1 - q.2.1) q.2.2 := by
  induction p with
  | nil => simpa [ev] using contDiff_const (c := (0 : ℝ))
  | cons m p ih =>
    have : (fun q : ℝ × ℝ × ℝ => ev (m :: p) (q.1 + q.2.1) (q.1 - q.2.1) q.2.2) =
        fun q => evm m (q.1 + q.2.1) (q.1 - q.2.1) q.2.2 + ev p (q.1 + q.2.1) (q.1 - q.2.1) q.2.2 := by
      funext q; exact ev_cons m p _ _ _
    rw [this]
    exact (by unfold evm; fun_prop :
      ContDiff ℝ 1 fun q : ℝ × ℝ × ℝ => evm m (q.1 + q.2.1) (q.1 - q.2.1) q.2.2).add ih

theorem psi_differentiable (P : PolyL) (ζ : ℚ) : Differentiable ℝ (psi P ζ) := by
  unfold psi
  exact (by fun_prop : Differentiable ℝ fun q : ℝ × ℝ × ℝ => exp (-((ζ : ℝ) / 2) * (q.1 + q.2.1))).mul
    (differentiable_ev_lin P)

theorem psi_contDiff (P : PolyL) (ζ : ℚ) : ContDiff ℝ 1 (psi P ζ) := by
  unfold psi
  exact (by fun_prop : ContDiff ℝ 1 fun q : ℝ × ℝ × ℝ => exp (-((ζ : ℝ) / 2) * (q.1 + q.2.1))).mul
    (contDiff_ev_lin P)

theorem fderiv_eq_line (P : PolyL) (ζ : ℚ) (q v : ℝ × ℝ × ℝ) {d : ℝ}
    (h : HasDerivAt (fun x : ℝ => psi P ζ (q + x • v)) d 0) : fderiv ℝ (psi P ζ) q v = d :=
  ((psi_differentiable P ζ q).hasFDerivAt.hasLineDerivAt v).unique h

theorem psi_da (P : PolyL) (ζ : ℚ) (a b c : ℝ) :
    fderiv ℝ (psi P ζ) (a, b, c) (1, 0, 0) =
      exp (-((ζ : ℝ) / 2) * (a + b)) *
        (ev (Qs P ζ) (a + b) (a - b) c + ev (dT P) (a + b) (a - b) c) := by
  apply fderiv_eq_line
  have hE : HasDerivAt (fun x : ℝ => exp (-((ζ : ℝ) / 2) * (a + x + b)))
      (exp (-((ζ : ℝ) / 2) * (a + b)) * (-((ζ : ℝ) / 2))) 0 := by
    have := ((((hasDerivAt_id (0 : ℝ)).const_add a).add_const b).const_mul (-((ζ : ℝ) / 2))).exp
    simpa using this
  have hG := hasDerivAt_ev_diag P (a + b) (a - b) c
  have := hE.mul hG
  convert this using 1
  · funext x
    simp only [psi, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_one, mul_zero, add_zero]
    congr 2 <;> ring
  · simp only [Qs, ev_append, ev_smul, add_zero]
    push_cast
    ring

theorem psi_db (P : PolyL) (ζ : ℚ) (a b c : ℝ) :
    fderiv ℝ (psi P ζ) (a, b, c) (0, 1, 0) =
      exp (-((ζ : ℝ) / 2) * (a + b)) *
        (ev (Qs P ζ) (a + b) (a - b) c - ev (dT P) (a + b) (a - b) c) := by
  apply fderiv_eq_line
  have hE : HasDerivAt (fun x : ℝ => exp (-((ζ : ℝ) / 2) * (a + (b + x))))
      (exp (-((ζ : ℝ) / 2) * (a + b)) * (-((ζ : ℝ) / 2))) 0 := by
    have := ((((hasDerivAt_id (0 : ℝ)).const_add b).const_add a).const_mul (-((ζ : ℝ) / 2))).exp
    simpa using this
  have hG := hasDerivAt_ev_anti P (a + b) (a - b) c
  have := hE.mul hG
  convert this using 1
  · funext x
    simp only [psi, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_one, mul_zero, add_zero]
    congr 2 <;> ring
  · simp only [Qs, ev_append, ev_smul, add_zero, sub_zero]
    push_cast
    ring

theorem psi_dc (P : PolyL) (ζ : ℚ) (a b c : ℝ) :
    fderiv ℝ (psi P ζ) (a, b, c) (0, 0, 1) =
      exp (-((ζ : ℝ) / 2) * (a + b)) * ev (dU P) (a + b) (a - b) c := by
  apply fderiv_eq_line
  have hG : HasDerivAt (fun x : ℝ => ev P (a + b) (a - b) (c + x)) (ev (dU P) (a + b) (a - b) c) 0 :=
    HasDerivAt.comp_const_add c 0 (by simpa using hasDerivAt_ev_u P (a + b) (a - b) c)
  have := hG.const_mul (exp (-((ζ : ℝ) / 2) * (a + b)))
  convert this using 1
  · funext x
    simp only [psi, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_one, mul_zero, add_zero]

theorem psi_sq (P : PolyL) (ζ : ℚ) (a b c : ℝ) :
    psi P ζ (a, b, c) ^ 2 = exp (-((ζ : ℝ) * (a + b))) * ev P (a + b) (a - b) c ^ 2 := by
  simp only [psi, mul_pow]
  rw [← Real.exp_nat_mul]
  congr 2
  push_cast; ring

theorem ev_listN (P : PolyL) (a b c : ℝ) :
    ev (listN P) (a + b) (a - b) c = ev P (a + b) (a - b) c ^ 2 * (a * b * c) := by
  simp only [listN, ev_mul, ev_cons, ev_nil, evm]; push_cast; ring

theorem ev_listV1 (P : PolyL) (a b c : ℝ) :
    ev (listV1 P) (a + b) (a - b) c = ev P (a + b) (a - b) c ^ 2 * (b * c) := by
  simp only [listV1, ev_mul, ev_cons, ev_nil, evm]; push_cast; ring

theorem ev_listV2 (P : PolyL) (a b c : ℝ) :
    ev (listV2 P) (a + b) (a - b) c = ev P (a + b) (a - b) c ^ 2 * (a * c) := by
  simp only [listV2, ev_mul, ev_cons, ev_nil, evm]; push_cast; ring

theorem ev_listVee (P : PolyL) (a b c : ℝ) :
    ev (listVee P) (a + b) (a - b) c = ev P (a + b) (a - b) c ^ 2 * (a * b) := by
  simp only [listVee, ev_mul, ev_cons, ev_nil, evm]; push_cast; ring

theorem ev_listK (P : PolyL) (ζ : ℚ) (a b c : ℝ) :
    ev (listK P ζ) (a + b) (a - b) c =
      (ev (Qs P ζ) (a + b) (a - b) c ^ 2 + ev (dT P) (a + b) (a - b) c ^ 2 +
          ev (dU P) (a + b) (a - b) c ^ 2) * (((a + b) ^ 2 - (a - b) ^ 2) * c / 2) +
        ev (Qs P ζ) (a + b) (a - b) c * ev (dU P) (a + b) (a - b) c * ((a + b) * (c ^ 2 - (a - b) ^ 2)) +
        ev (dT P) (a + b) (a - b) c * ev (dU P) (a + b) (a - b) c * ((a - b) * ((a + b) ^ 2 - c ^ 2)) := by
  simp only [listK, ev_append, ev_mul, ev_cons, ev_nil, evm]; push_cast; ring

theorem id_N (P : PolyL) (ζ : ℚ) (a b c : ℝ) :
    a * b * c * psi P ζ (a, b, c) ^ 2 = ev (listN P) (a + b) (a - b) c * exp (-((ζ : ℝ) * (a + b))) := by
  rw [psi_sq, ev_listN]; ring

theorem id_V1 (P : PolyL) (ζ : ℚ) {a : ℝ} (ha : a ≠ 0) (b c : ℝ) :
    a * b * c * (psi P ζ (a, b, c) ^ 2 / a) =
      ev (listV1 P) (a + b) (a - b) c * exp (-((ζ : ℝ) * (a + b))) := by
  rw [psi_sq, ev_listV1]; field_simp

theorem id_V2 (P : PolyL) (ζ : ℚ) (a : ℝ) {b : ℝ} (hb : b ≠ 0) (c : ℝ) :
    a * b * c * (psi P ζ (a, b, c) ^ 2 / b) =
      ev (listV2 P) (a + b) (a - b) c * exp (-((ζ : ℝ) * (a + b))) := by
  rw [psi_sq, ev_listV2]; field_simp

theorem id_Vee (P : PolyL) (ζ : ℚ) (a b : ℝ) {c : ℝ} (hc : c ≠ 0) :
    a * b * c * (psi P ζ (a, b, c) ^ 2 / c) =
      ev (listVee P) (a + b) (a - b) c * exp (-((ζ : ℝ) * (a + b))) := by
  rw [psi_sq, ev_listVee]; field_simp

theorem id_K (P : PolyL) (ζ : ℚ) {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    a * b * c * kinH (psi P ζ) a b c =
      ev (listK P ζ) (a + b) (a - b) c * exp (-((ζ : ℝ) * (a + b))) := by
  have hE : exp (-((ζ : ℝ) / 2) * (a + b)) * exp (-((ζ : ℝ) / 2) * (a + b)) =
      exp (-((ζ : ℝ) * (a + b))) := by
    rw [← Real.exp_add]; congr 1; ring
  simp only [kinH]
  rw [psi_da, psi_db, psi_dc, ev_listK, ← hE]
  field_simp
  ring

end

end RecognitionPhysics.Derivation.Foundation.HeliumTrialGlue
