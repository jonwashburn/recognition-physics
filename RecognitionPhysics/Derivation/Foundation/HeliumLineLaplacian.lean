import RecognitionPhysics.Derivation.Foundation.HeliumHamPoly

namespace RecognitionPhysics.Derivation.Foundation.HeliumLineLaplacian

open Filter Topology HylleraasPolyList HPoly HylleraasTrial AtomicForms HeliumHamPoly

theorem eval_du_dt (p : HPoly) (s t u : ℝ) : eval (du (dt p)) s t u = eval (dt (du p)) s t u := by
  induction p with
  | nil => rfl
  | cons m p ih =>
    simp only [du, dt, List.map_cons, eval_cons] at ih ⊢
    rw [ih]
    simp only [evalM]
    push_cast
    ring

theorem eval_du_qS (ζ : ℚ) (p : HPoly) (s t u : ℝ) :
    eval (du (qS p ζ)) s t u = eval (qS (du p) ζ) s t u := by
  induction p with
  | nil => rfl
  | cons m p ih =>
    simp only [qS, du, ds, smul, List.map_append, List.map_cons, List.cons_append, eval_append,
      eval_cons] at ih ⊢
    simp only [evalM]
    push_cast at ih ⊢
    linear_combination ih

section weights

variable {s t u : ℝ}

theorem eval_wL1 : eval wL1 s t u = (s ^ 2 - t ^ 2) * u / 2 := by
  simp only [wL1, eval, evalM, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast; ring

theorem eval_wL3 : eval wL3 s t u = s ^ 2 - t ^ 2 := by
  simp only [wL3, eval, evalM, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast; ring

theorem eval_su : eval [⟨2, 1, 0, 1⟩] s t u = 2 * s * u := by
  simp only [eval, evalM, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast; ring

theorem eval_tu : eval [⟨-2, 0, 1, 1⟩] s t u = -2 * t * u := by
  simp only [eval, evalM, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast; ring

theorem eval_potPoly : eval potPoly s t u = -2 * s * u + (s ^ 2 - t ^ 2) / 4 := by
  simp only [potPoly, eval, evalM, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast; ring

end weights

theorem eval_lapPoly (P : HPoly) (ζ : ℚ) (s t u : ℝ) :
    eval (lapPoly P ζ) s t u =
      (s ^ 2 - t ^ 2) * u / 2 *
          (eval (qS (qS P ζ) ζ) s t u + eval (dt (dt P)) s t u + eval (du (du P)) s t u) +
        2 * s * u * eval (qS P ζ) s t u - 2 * t * u * eval (dt P) s t u +
        (s ^ 2 - t ^ 2) * eval (du P) s t u + s * (u ^ 2 - t ^ 2) * eval (qS (du P) ζ) s t u +
        t * (s ^ 2 - u ^ 2) * eval (dt (du P)) s t u := by
  simp only [lapPoly, eval_append, eval_mul, eval_wL1, eval_wL3, eval_wK2, eval_wK3, eval_su,
    eval_tu]
  ring

noncomputable section

def radL (p1 p2 p3 v1 v2 v3 t : ℝ) : ℝ :=
  √((p1 + t * v1) ^ 2 + (p2 + t * v2) ^ 2 + (p3 + t * v3) ^ 2)

def radD (p1 p2 p3 v1 v2 v3 t : ℝ) : ℝ :=
  ((p1 + t * v1) * v1 + (p2 + t * v2) * v2 + (p3 + t * v3) * v3) / radL p1 p2 p3 v1 v2 v3 t

theorem hasDerivAt_affine (p v τ : ℝ) : HasDerivAt (fun t : ℝ => p + t * v) v τ := by
  simpa using ((hasDerivAt_id τ).mul_const v).const_add p

theorem hasDerivAt_radL (p1 p2 p3 v1 v2 v3 τ : ℝ) (h : 0 < radL p1 p2 p3 v1 v2 v3 τ) :
    HasDerivAt (radL p1 p2 p3 v1 v2 v3) (radD p1 p2 p3 v1 v2 v3 τ) τ := by
  have hN : 0 < (p1 + τ * v1) ^ 2 + (p2 + τ * v2) ^ 2 + (p3 + τ * v3) ^ 2 := Real.sqrt_pos.mp h
  have hin : HasDerivAt (fun t : ℝ => (p1 + t * v1) ^ 2 + (p2 + t * v2) ^ 2 + (p3 + t * v3) ^ 2)
      (2 * ((p1 + τ * v1) * v1 + (p2 + τ * v2) * v2 + (p3 + τ * v3) * v3)) τ := by
    refine ((((hasDerivAt_affine p1 v1 τ).fun_pow 2).add
      ((hasDerivAt_affine p2 v2 τ).fun_pow 2)).add
        ((hasDerivAt_affine p3 v3 τ).fun_pow 2)).congr_deriv ?_
    norm_num
    ring
  have hr : radL p1 p2 p3 v1 v2 v3 τ ≠ 0 := h.ne'
  refine (hin.sqrt hN.ne').congr_deriv ?_
  unfold radD
  unfold radL at hr ⊢
  field_simp

theorem hasDerivAt_radD (p1 p2 p3 v1 v2 v3 : ℝ) (h : 0 < radL p1 p2 p3 v1 v2 v3 0) :
    HasDerivAt (radD p1 p2 p3 v1 v2 v3)
      ((v1 ^ 2 + v2 ^ 2 + v3 ^ 2 - radD p1 p2 p3 v1 v2 v3 0 ^ 2) / radL p1 p2 p3 v1 v2 v3 0) 0 := by
  have hn : HasDerivAt
      (fun t : ℝ => (p1 + t * v1) * v1 + (p2 + t * v2) * v2 + (p3 + t * v3) * v3)
      (v1 ^ 2 + v2 ^ 2 + v3 ^ 2) 0 := by
    refine ((((hasDerivAt_affine p1 v1 0).mul_const v1).add
      ((hasDerivAt_affine p2 v2 0).mul_const v2)).add
        ((hasDerivAt_affine p3 v3 0).mul_const v3)).congr_deriv ?_
    ring
  have hd := hasDerivAt_radL p1 p2 p3 v1 v2 v3 0 h
  have hr : radL p1 p2 p3 v1 v2 v3 0 ≠ 0 := h.ne'
  refine (hn.fun_div hd hr).congr_deriv ?_
  unfold radD
  field_simp

theorem eventually_hasDerivAt_radL (p1 p2 p3 v1 v2 v3 : ℝ) (h : 0 < radL p1 p2 p3 v1 v2 v3 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (radL p1 p2 p3 v1 v2 v3) (radD p1 p2 p3 v1 v2 v3 t) t := by
  have hc : Continuous (radL p1 p2 p3 v1 v2 v3) := by
    have : Continuous fun t : ℝ =>
        √((p1 + t * v1) ^ 2 + (p2 + t * v2) ^ 2 + (p3 + t * v3) ^ 2) := by fun_prop
    exact this
  filter_upwards [(hc.tendsto 0).eventually_const_lt h] with t ht
  exact hasDerivAt_radL p1 p2 p3 v1 v2 v3 t ht

theorem hasDerivAt_psi_curve (ζ : ℚ) (X : HPoly) {f g h : ℝ → ℝ} {f' g' h' τ : ℝ}
    (hf : HasDerivAt f f' τ) (hg : HasDerivAt g g' τ) (hh : HasDerivAt h h' τ) :
    HasDerivAt (fun t => psi X ζ (f t, g t, h t))
      (psi (qS X ζ) ζ (f τ, g τ, h τ) * (f' + g') + psi (dt X) ζ (f τ, g τ, h τ) * (f' - g') +
        psi (du X) ζ (f τ, g τ, h τ) * h') τ := by
  obtain ⟨D, hD, hv⟩ := hasFDerivAt_psi X ζ (f τ, g τ, h τ)
  refine (hD.comp_hasDerivAt τ (hf.prodMk (hg.prodMk hh))).congr_deriv ?_
  rw [hv]
  simp only [psi_apply]
  ring

variable (P : HPoly) (ζ : ℚ)

def second (a b c x1 x2 x3 y1 y2 y3 : ℝ) : ℝ :=
  ((psi (qS (qS P ζ) ζ) ζ (a, b, c) * (x1 + x2) + psi (dt (qS P ζ)) ζ (a, b, c) * (x1 - x2) +
        psi (du (qS P ζ)) ζ (a, b, c) * x3) * (x1 + x2) +
      psi (qS P ζ) ζ (a, b, c) * (y1 + y2)) +
    ((psi (qS (dt P) ζ) ζ (a, b, c) * (x1 + x2) + psi (dt (dt P)) ζ (a, b, c) * (x1 - x2) +
        psi (du (dt P)) ζ (a, b, c) * x3) * (x1 - x2) +
      psi (dt P) ζ (a, b, c) * (y1 - y2)) +
    ((psi (qS (du P) ζ) ζ (a, b, c) * (x1 + x2) + psi (dt (du P)) ζ (a, b, c) * (x1 - x2) +
        psi (du (du P)) ζ (a, b, c) * x3) * x3 +
      psi (du P) ζ (a, b, c) * y3)

theorem deriv_deriv_curve {f g h f1 g1 h1 : ℝ → ℝ} {y1 y2 y3 : ℝ}
    (hf : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt f (f1 t) t)
    (hg : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt g (g1 t) t)
    (hh : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt h (h1 t) t)
    (hf1 : HasDerivAt f1 y1 0) (hg1 : HasDerivAt g1 y2 0) (hh1 : HasDerivAt h1 y3 0) :
    deriv (deriv fun t => psi P ζ (f t, g t, h t)) 0 =
      second P ζ (f 0) (g 0) (h 0) (f1 0) (g1 0) (h1 0) y1 y2 y3 := by
  have hev : deriv (fun t => psi P ζ (f t, g t, h t)) =ᶠ[𝓝 0] fun t =>
      psi (qS P ζ) ζ (f t, g t, h t) * (f1 t + g1 t) +
        psi (dt P) ζ (f t, g t, h t) * (f1 t - g1 t) + psi (du P) ζ (f t, g t, h t) * h1 t := by
    filter_upwards [hf, hg, hh] with t hft hgt hht
    exact (hasDerivAt_psi_curve ζ P hft hgt hht).deriv
  rw [hev.deriv_eq]
  have hf0 := hf.self_of_nhds
  have hg0 := hg.self_of_nhds
  have hh0 := hh.self_of_nhds
  have dQ := hasDerivAt_psi_curve ζ (qS P ζ) hf0 hg0 hh0
  have dT := hasDerivAt_psi_curve ζ (dt P) hf0 hg0 hh0
  have dU := hasDerivAt_psi_curve ζ (du P) hf0 hg0 hh0
  refine (((dQ.mul (hf1.add hg1)).add (dT.mul (hf1.sub hg1))).add (dU.mul hh1)).deriv.trans ?_
  simp only [second, Pi.add_apply, Pi.sub_apply]

def dl (i k : Fin 6) : ℝ := if k = i then 1 else 0

theorem coord (z : Space 6) (i k : Fin 6) (t : ℝ) :
    (z + t • EuclideanSpace.single i (1 : ℝ)) k = z k + t * dl i k := by
  rw [PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single_apply, smul_eq_mul, dl]

theorem r1_line (z : Space 6) (i : Fin 6) (t : ℝ) :
    r1 (z + t • EuclideanSpace.single i (1 : ℝ)) =
      radL (z 0) (z 1) (z 2) (dl i 0) (dl i 1) (dl i 2) t := by
  simp only [r1, radL, coord]

theorem r2_line (z : Space 6) (i : Fin 6) (t : ℝ) :
    r2 (z + t • EuclideanSpace.single i (1 : ℝ)) =
      radL (z 3) (z 4) (z 5) (dl i 3) (dl i 4) (dl i 5) t := by
  simp only [r2, radL, coord]

theorem r12_line (z : Space 6) (i : Fin 6) (t : ℝ) :
    r12 (z + t • EuclideanSpace.single i (1 : ℝ)) =
      radL (z 0 - z 3) (z 1 - z 4) (z 2 - z 5) (dl i 0 - dl i 3) (dl i 1 - dl i 4)
        (dl i 2 - dl i 5) t := by
  simp only [r12, radL, coord]
  congr 1
  ring

theorem axisLine_Phi (z : Space 6) (i : Fin 6) :
    axisLine (Phi P ζ) z i = fun t => psi P ζ
      (radL (z 0) (z 1) (z 2) (dl i 0) (dl i 1) (dl i 2) t,
        radL (z 3) (z 4) (z 5) (dl i 3) (dl i 4) (dl i 5) t,
        radL (z 0 - z 3) (z 1 - z 4) (z 2 - z 5) (dl i 0 - dl i 3) (dl i 1 - dl i 4)
          (dl i 2 - dl i 5) t) := by
  funext t
  simp only [axisLine, Phi, r1_line, r2_line, r12_line]

theorem radL1_zero (z : Space 6) (i : Fin 6) :
    radL (z 0) (z 1) (z 2) (dl i 0) (dl i 1) (dl i 2) 0 = r1 z := by
  simp only [radL, zero_mul, add_zero]; rfl

theorem radL2_zero (z : Space 6) (i : Fin 6) :
    radL (z 3) (z 4) (z 5) (dl i 3) (dl i 4) (dl i 5) 0 = r2 z := by
  simp only [radL, zero_mul, add_zero]; rfl

theorem radL12_zero (z : Space 6) (i : Fin 6) :
    radL (z 0 - z 3) (z 1 - z 4) (z 2 - z 5) (dl i 0 - dl i 3) (dl i 1 - dl i 4)
      (dl i 2 - dl i 5) 0 = r12 z := by
  simp only [radL, zero_mul, add_zero]; rfl

def vel1 (z : Space 6) (i : Fin 6) : ℝ := (z 0 * dl i 0 + z 1 * dl i 1 + z 2 * dl i 2) / r1 z

def vel2 (z : Space 6) (i : Fin 6) : ℝ := (z 3 * dl i 3 + z 4 * dl i 4 + z 5 * dl i 5) / r2 z

def vel3 (z : Space 6) (i : Fin 6) : ℝ :=
  ((z 0 - z 3) * (dl i 0 - dl i 3) + (z 1 - z 4) * (dl i 1 - dl i 4) +
    (z 2 - z 5) * (dl i 2 - dl i 5)) / r12 z

def acc1 (z : Space 6) (i : Fin 6) : ℝ :=
  (dl i 0 ^ 2 + dl i 1 ^ 2 + dl i 2 ^ 2 - vel1 z i ^ 2) / r1 z

def acc2 (z : Space 6) (i : Fin 6) : ℝ :=
  (dl i 3 ^ 2 + dl i 4 ^ 2 + dl i 5 ^ 2 - vel2 z i ^ 2) / r2 z

def acc3 (z : Space 6) (i : Fin 6) : ℝ :=
  ((dl i 0 - dl i 3) ^ 2 + (dl i 1 - dl i 4) ^ 2 + (dl i 2 - dl i 5) ^ 2 - vel3 z i ^ 2) / r12 z

theorem radD1_zero (z : Space 6) (i : Fin 6) :
    radD (z 0) (z 1) (z 2) (dl i 0) (dl i 1) (dl i 2) 0 = vel1 z i := by
  rw [radD, radL1_zero]; simp only [zero_mul, add_zero]; rfl

theorem radD2_zero (z : Space 6) (i : Fin 6) :
    radD (z 3) (z 4) (z 5) (dl i 3) (dl i 4) (dl i 5) 0 = vel2 z i := by
  rw [radD, radL2_zero]; simp only [zero_mul, add_zero]; rfl

theorem radD12_zero (z : Space 6) (i : Fin 6) :
    radD (z 0 - z 3) (z 1 - z 4) (z 2 - z 5) (dl i 0 - dl i 3) (dl i 1 - dl i 4)
      (dl i 2 - dl i 5) 0 = vel3 z i := by
  rw [radD, radL12_zero]; simp only [zero_mul, add_zero]; rfl

theorem axis_second {z : Space 6} (h1 : 0 < r1 z) (h2 : 0 < r2 z) (h12 : 0 < r12 z) (i : Fin 6) :
    deriv (deriv (axisLine (Phi P ζ) z i)) 0 =
      second P ζ (r1 z) (r2 z) (r12 z) (vel1 z i) (vel2 z i) (vel3 z i) (acc1 z i) (acc2 z i)
        (acc3 z i) := by
  have p1 : 0 < radL (z 0) (z 1) (z 2) (dl i 0) (dl i 1) (dl i 2) 0 := by
    rw [radL1_zero]; exact h1
  have p2 : 0 < radL (z 3) (z 4) (z 5) (dl i 3) (dl i 4) (dl i 5) 0 := by
    rw [radL2_zero]; exact h2
  have p3 : 0 < radL (z 0 - z 3) (z 1 - z 4) (z 2 - z 5) (dl i 0 - dl i 3) (dl i 1 - dl i 4)
      (dl i 2 - dl i 5) 0 := by
    rw [radL12_zero]; exact h12
  rw [axisLine_Phi, deriv_deriv_curve P ζ (eventually_hasDerivAt_radL _ _ _ _ _ _ p1)
    (eventually_hasDerivAt_radL _ _ _ _ _ _ p2) (eventually_hasDerivAt_radL _ _ _ _ _ _ p3)
    (hasDerivAt_radD _ _ _ _ _ _ p1) (hasDerivAt_radD _ _ _ _ _ _ p2)
    (hasDerivAt_radD _ _ _ _ _ _ p3)]
  rw [radD1_zero, radD2_zero, radD12_zero, radL1_zero, radL2_zero, radL12_zero]
  rfl

theorem sum_second (a b c S11 S12 S22 S13 S23 S33 Y1 Y2 Y3 : ℝ) (x1 x2 x3 y1 y2 y3 : Fin 6 → ℝ)
    (e11 : ∑ i, x1 i * x1 i = S11) (e12 : ∑ i, x1 i * x2 i = S12)
    (e22 : ∑ i, x2 i * x2 i = S22) (e13 : ∑ i, x1 i * x3 i = S13)
    (e23 : ∑ i, x2 i * x3 i = S23) (e33 : ∑ i, x3 i * x3 i = S33)
    (f1 : ∑ i, y1 i = Y1) (f2 : ∑ i, y2 i = Y2) (f3 : ∑ i, y3 i = Y3) :
    ∑ i, second P ζ a b c (x1 i) (x2 i) (x3 i) (y1 i) (y2 i) (y3 i) =
      psi (qS (qS P ζ) ζ) ζ (a, b, c) * (S11 + 2 * S12 + S22) +
        (psi (dt (qS P ζ)) ζ (a, b, c) + psi (qS (dt P) ζ) ζ (a, b, c)) * (S11 - S22) +
        (psi (du (qS P ζ)) ζ (a, b, c) + psi (qS (du P) ζ) ζ (a, b, c)) * (S13 + S23) +
        psi (dt (dt P)) ζ (a, b, c) * (S11 - 2 * S12 + S22) +
        (psi (du (dt P)) ζ (a, b, c) + psi (dt (du P)) ζ (a, b, c)) * (S13 - S23) +
        psi (du (du P)) ζ (a, b, c) * S33 +
        psi (qS P ζ) ζ (a, b, c) * (Y1 + Y2) + psi (dt P) ζ (a, b, c) * (Y1 - Y2) +
        psi (du P) ζ (a, b, c) * Y3 := by
  rw [← e11, ← e12, ← e22, ← e13, ← e23, ← e33, ← f1, ← f2, ← f3]
  simp only [second, Fin.sum_univ_six]
  ring

section sums

variable {z : Space 6}

theorem r1_sq (z : Space 6) : r1 z ^ 2 = z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem r2_sq (z : Space 6) : r2 z ^ 2 = z 3 ^ 2 + z 4 ^ 2 + z 5 ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem r12_sq (z : Space 6) :
    r12 z ^ 2 = (z 0 - z 3) ^ 2 + (z 1 - z 4) ^ 2 + (z 2 - z 5) ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem sum11 (h1 : 0 < r1 z) : ∑ i, vel1 z i * vel1 z i = 1 := by
  have ha := h1.ne'
  simp [Fin.sum_univ_six, vel1, dl]
  field_simp
  linear_combination (r1_sq z).symm

theorem sum22 (h2 : 0 < r2 z) : ∑ i, vel2 z i * vel2 z i = 1 := by
  have hb := h2.ne'
  simp [Fin.sum_univ_six, vel2, dl]
  field_simp
  linear_combination (r2_sq z).symm

theorem sum12 : ∑ i, vel1 z i * vel2 z i = 0 := by
  simp [Fin.sum_univ_six, vel1, vel2, dl]

theorem sum33 (h12 : 0 < r12 z) : ∑ i, vel3 z i * vel3 z i = 2 := by
  have hc := h12.ne'
  simp [Fin.sum_univ_six, vel3, dl]
  field_simp
  linear_combination 2 * (r12_sq z).symm

theorem sum13 (h1 : 0 < r1 z) (h12 : 0 < r12 z) :
    ∑ i, vel1 z i * vel3 z i = (r1 z ^ 2 - r2 z ^ 2 + r12 z ^ 2) / (2 * r1 z * r12 z) := by
  have ha := h1.ne'
  have hc := h12.ne'
  rw [r1_sq, r2_sq, r12_sq]
  simp [Fin.sum_univ_six, vel1, vel3, dl]
  field_simp
  ring

theorem sum23 (h2 : 0 < r2 z) (h12 : 0 < r12 z) :
    ∑ i, vel2 z i * vel3 z i = (r2 z ^ 2 - r1 z ^ 2 + r12 z ^ 2) / (2 * r2 z * r12 z) := by
  have hb := h2.ne'
  have hc := h12.ne'
  rw [r1_sq, r2_sq, r12_sq]
  simp [Fin.sum_univ_six, vel2, vel3, dl]
  field_simp
  ring

theorem sumY1 (h1 : 0 < r1 z) : ∑ i, acc1 z i = 2 / r1 z := by
  have e : ∑ i, acc1 z i = (3 - ∑ i, vel1 z i * vel1 z i) / r1 z := by
    simp only [acc1, Fin.sum_univ_six, pow_two]
    simp [dl]
    ring
  rw [e, sum11 h1]
  norm_num

theorem sumY2 (h2 : 0 < r2 z) : ∑ i, acc2 z i = 2 / r2 z := by
  have e : ∑ i, acc2 z i = (3 - ∑ i, vel2 z i * vel2 z i) / r2 z := by
    simp only [acc2, Fin.sum_univ_six, pow_two]
    simp [dl]
    ring
  rw [e, sum22 h2]
  norm_num

theorem sumY3 (h12 : 0 < r12 z) : ∑ i, acc3 z i = 4 / r12 z := by
  have e : ∑ i, acc3 z i = (6 - ∑ i, vel3 z i * vel3 z i) / r12 z := by
    simp only [acc3, Fin.sum_univ_six, pow_two]
    simp [dl]
    ring
  rw [e, sum33 h12]
  norm_num

end sums

theorem final_identity (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    psi (qS (qS P ζ) ζ) ζ (a, b, c) * (1 + 2 * 0 + 1) +
        (psi (dt (qS P ζ)) ζ (a, b, c) + psi (qS (dt P) ζ) ζ (a, b, c)) * (1 - 1) +
        (psi (du (qS P ζ)) ζ (a, b, c) + psi (qS (du P) ζ) ζ (a, b, c)) *
          ((a ^ 2 - b ^ 2 + c ^ 2) / (2 * a * c) + (b ^ 2 - a ^ 2 + c ^ 2) / (2 * b * c)) +
        psi (dt (dt P)) ζ (a, b, c) * (1 - 2 * 0 + 1) +
        (psi (du (dt P)) ζ (a, b, c) + psi (dt (du P)) ζ (a, b, c)) *
          ((a ^ 2 - b ^ 2 + c ^ 2) / (2 * a * c) - (b ^ 2 - a ^ 2 + c ^ 2) / (2 * b * c)) +
        psi (du (du P)) ζ (a, b, c) * 2 +
        psi (qS P ζ) ζ (a, b, c) * (2 / a + 2 / b) + psi (dt P) ζ (a, b, c) * (2 / a - 2 / b) +
        psi (du P) ζ (a, b, c) * (4 / c) =
      2 * ((-2 / a - 2 / b + 1 / c) * psi P ζ (a, b, c) - Hpsi P ζ (a, b, c)) := by
  have ha' := ha.ne'
  have hb' := hb.ne'
  have hc' := hc.ne'
  simp only [psi_apply, Hpsi, ev, hamPoly, eval_append, eval_smul, eval_mul, eval_lapPoly,
    eval_potPoly, eval_du_qS, eval_du_dt]
  push_cast
  field_simp
  ring

theorem contDiff_psi_all {n : WithTop ℕ∞} : ContDiff ℝ n (psi P ζ) := by
  unfold psi
  exact (by fun_prop : ContDiff ℝ n fun x : ℝ × ℝ × ℝ =>
    Real.exp (-((ζ : ℝ) / 2 * (x.1 + x.2.1)))).mul
      (contDiff_eval P (by fun_prop) (by fun_prop) (by fun_prop))

theorem contDiff_coord (k : Fin 6) {n : WithTop ℕ∞} : ContDiff ℝ n fun w : Space 6 => w k :=
  (EuclideanSpace.proj k : Space 6 →L[ℝ] ℝ).contDiff

theorem contDiffAt_r1 {n : WithTop ℕ∞} {z : Space 6} (h : 0 < r1 z) : ContDiffAt ℝ n r1 z := by
  have hs : z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 ≠ 0 := (Real.sqrt_pos.mp h).ne'
  exact ((((contDiff_coord 0).pow 2).add ((contDiff_coord 1).pow 2)).add
    ((contDiff_coord 2).pow 2)).contDiffAt.sqrt hs

theorem contDiffAt_r2 {n : WithTop ℕ∞} {z : Space 6} (h : 0 < r2 z) : ContDiffAt ℝ n r2 z := by
  have hs : z 3 ^ 2 + z 4 ^ 2 + z 5 ^ 2 ≠ 0 := (Real.sqrt_pos.mp h).ne'
  exact ((((contDiff_coord 3).pow 2).add ((contDiff_coord 4).pow 2)).add
    ((contDiff_coord 5).pow 2)).contDiffAt.sqrt hs

theorem contDiffAt_r12 {n : WithTop ℕ∞} {z : Space 6} (h : 0 < r12 z) :
    ContDiffAt ℝ n r12 z := by
  have hs : (z 0 - z 3) ^ 2 + (z 1 - z 4) ^ 2 + (z 2 - z 5) ^ 2 ≠ 0 :=
    (Real.sqrt_pos.mp h).ne'
  exact (((((contDiff_coord 0).sub (contDiff_coord 3)).pow 2).add
    (((contDiff_coord 1).sub (contDiff_coord 4)).pow 2)).add
      (((contDiff_coord 2).sub (contDiff_coord 5)).pow 2)).contDiffAt.sqrt hs

theorem contDiffAt_Phi_all {n : WithTop ℕ∞} {z : Space 6} (h1 : 0 < r1 z) (h2 : 0 < r2 z)
    (h12 : 0 < r12 z) : ContDiffAt ℝ n (Phi P ζ) z :=
  (contDiff_psi_all P ζ).contDiffAt.comp z
    ((contDiffAt_r1 h1).prodMk ((contDiffAt_r2 h2).prodMk (contDiffAt_r12 h12)))

theorem contDiffAt_Phi {z : Space 6} (h1 : 0 < r1 z) (h2 : 0 < r2 z) (h12 : 0 < r12 z) :
    ContDiffAt ℝ 2 (Phi P ζ) z :=
  contDiffAt_Phi_all P ζ h1 h2 h12

theorem hasDerivAt_axisLine {z : Space 6} (h1 : 0 < r1 z) (h2 : 0 < r2 z) (h12 : 0 < r12 z)
    (i : Fin 6) :
    HasDerivAt (axisLine (Phi P ζ) z i) (fderiv ℝ (Phi P ζ) z (EuclideanSpace.single i 1)) 0 :=
  ((contDiffAt_Phi_all (n := 1) P ζ h1 h2 h12).differentiableAt_one).hasFDerivAt.hasLineDerivAt _

theorem deriv_axisLine {z : Space 6} (h1 : 0 < r1 z) (h2 : 0 < r2 z) (h12 : 0 < r12 z)
    (i : Fin 6) :
    deriv (axisLine (Phi P ζ) z i) 0 = fderiv ℝ (Phi P ζ) z (EuclideanSpace.single i 1) :=
  (hasDerivAt_axisLine P ζ h1 h2 h12 i).deriv

theorem eventually_differentiableAt_axisLine {z : Space 6} (h1 : 0 < r1 z) (h2 : 0 < r2 z)
    (h12 : 0 < r12 z) (i : Fin 6) :
    ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ (axisLine (Phi P ζ) z i) t := by
  have p1 : 0 < radL (z 0) (z 1) (z 2) (dl i 0) (dl i 1) (dl i 2) 0 := by
    rw [radL1_zero]; exact h1
  have p2 : 0 < radL (z 3) (z 4) (z 5) (dl i 3) (dl i 4) (dl i 5) 0 := by
    rw [radL2_zero]; exact h2
  have p3 : 0 < radL (z 0 - z 3) (z 1 - z 4) (z 2 - z 5) (dl i 0 - dl i 3) (dl i 1 - dl i 4)
      (dl i 2 - dl i 5) 0 := by
    rw [radL12_zero]; exact h12
  rw [axisLine_Phi]
  filter_upwards [eventually_hasDerivAt_radL _ _ _ _ _ _ p1,
    eventually_hasDerivAt_radL _ _ _ _ _ _ p2, eventually_hasDerivAt_radL _ _ _ _ _ _ p3]
    with t ht1 ht2 ht3
  exact (hasDerivAt_psi_curve ζ P ht1 ht2 ht3).differentiableAt

theorem contDiffAt_axisLine {n : WithTop ℕ∞} {z : Space 6} (h1 : 0 < r1 z) (h2 : 0 < r2 z)
    (h12 : 0 < r12 z) (i : Fin 6) : ContDiffAt ℝ n (axisLine (Phi P ζ) z i) 0 := by
  have hl : ContDiff ℝ n fun t : ℝ => z + t • EuclideanSpace.single i (1 : ℝ) := by fun_prop
  have hz : z + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ) = z := by simp
  have hP : ContDiffAt ℝ n (Phi P ζ) (z + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)) := by
    rw [hz]; exact contDiffAt_Phi_all P ζ h1 h2 h12
  exact hP.comp 0 hl.contDiffAt

theorem line_laplacian {z : Space 6} (h1 : 0 < r1 z) (h2 : 0 < r2 z) (h12 : 0 < r12 z) :
    ∑ i : Fin 6, deriv (deriv (axisLine (Phi P ζ) z i)) 0 =
      2 * (Vc z * Phi P ζ z - HPhi P ζ z) := by
  rw [Finset.sum_congr rfl fun i _ => axis_second P ζ h1 h2 h12 i,
    sum_second P ζ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (sum11 h1) sum12 (sum22 h2)
      (sum13 h1 h12) (sum23 h2 h12) (sum33 h12) (sumY1 h1) (sumY2 h2) (sumY3 h12)]
  exact final_identity P ζ _ _ _ h1 h2 h12

theorem HPhi_T1 {z : Space 6} (h1 : 0 < r1 z) (h2 : 0 < r2 z) (h12 : 0 < r12 z) :
    HPhi T1 (27 / 8) z = Phi T1 (27 / 8) z *
      (-(27 / 16) ^ 2 + (27 / 16 - 2) * (1 / r1 z + 1 / r2 z) + 1 / r12 z) := by
  have ha := h1.ne'
  have hb := h2.ne'
  have hc := h12.ne'
  simp only [HPhi, Hpsi, Phi, psi_apply, ev]
  simp [T1, hamPoly, lapPoly, potPoly, wL1, wL3, wK2, wK3, qS, ds, dt, du, smul, mul, mulM,
    eval, evalM]
  field_simp
  ring

theorem line_laplacian_T1 {z : Space 6} (h1 : 0 < r1 z) (h2 : 0 < r2 z) (h12 : 0 < r12 z) :
    ∑ i : Fin 6, deriv (deriv (axisLine (Phi T1 (27 / 8)) z i)) 0 =
      Phi T1 (27 / 8) z * (2 * (27 / 16) ^ 2 - 2 * (27 / 16) * (1 / r1 z + 1 / r2 z)) := by
  rw [line_laplacian T1 (27 / 8) h1 h2 h12, HPhi_T1 h1 h2 h12, Vc]
  ring

end

end RecognitionPhysics.Derivation.Foundation.HeliumLineLaplacian
