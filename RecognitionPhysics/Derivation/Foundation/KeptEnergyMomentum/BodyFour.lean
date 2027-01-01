import Mathlib
import RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum.LightGroup

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum

open Filter Topology

noncomputable section

def bfP (m w g0 g1 g2 : ℝ) : ℝ :=
  -48*g0^2*g1^2*g2^2*w^2 + 16*g0^2*g1^2*g2^2 + 96*g0^2*g1^2*g2*w^2 - 32*g0^2*g1^2*g2 - 32*g0^2*g1^2*w^2 + 24*g0^2*g1^2 + 96*g0^2*g1*g2^2*w^2 - 32*g0^2*g1*g2^2 - 192*g0^2*g1*g2*w^2 + 64*g0^2*g1*g2 + 64*g0^2*g1*w^2 - 48*g0^2*g1 - 32*g0^2*g2^2*w^2 + 24*g0^2*g2^2 + 64*g0^2*g2*w^2 - 48*g0^2*g2 - 4*g0^2*m - 8*g0^2*w^2 - 12*g0^2 + 96*g0*g1^2*g2^2*w^2 - 32*g0*g1^2*g2^2 - 192*g0*g1^2*g2*w^2 + 64*g0*g1^2*g2 + 64*g0*g1^2*w^2 - 48*g0*g1^2 - 192*g0*g1*g2^2*w^2 + 64*g0*g1*g2^2 + 8*g0*g1*g2*m*w + 384*g0*g1*g2*w^2 + 32*g0*g1*g2*w - 128*g0*g1*g2 - 8*g0*g1*m*w - 128*g0*g1*w^2 - 32*g0*g1*w + 96*g0*g1 + 64*g0*g2^2*w^2 - 48*g0*g2^2 - 8*g0*g2*m*w - 128*g0*g2*w^2 - 32*g0*g2*w + 96*g0*g2 + 8*g0*m*w + 8*g0*m + 16*g0*w^2 + 32*g0*w + 24*g0 - 32*g1^2*g2^2*w^2 + 24*g1^2*g2^2 + 64*g1^2*g2*w^2 - 48*g1^2*g2 - 4*g1^2*m - 8*g1^2*w^2 - 12*g1^2 + 64*g1*g2^2*w^2 - 48*g1*g2^2 - 8*g1*g2*m*w - 128*g1*g2*w^2 - 32*g1*g2*w + 96*g1*g2 + 8*g1*m*w + 8*g1*m + 16*g1*w^2 + 32*g1*w + 24*g1 - 4*g2^2*m - 8*g2^2*w^2 - 12*g2^2 + 8*g2*m*w + 8*g2*m + 16*g2*w^2 + 32*g2*w + 24*g2 + m^2 - 4*m*w^2 - 8*m*w + 12*m - 20*w^2 - 32*w + 52

def bfP2 (m w r0 r1 r2 : ℝ) : ℝ :=
  -4*m*r0^2 - 8*m*r0*r1*w - 8*m*r0*r2*w - 4*m*r1^2 - 8*m*r1*r2*w - 4*m*r2^2 - 8*r0^2*w^2 - 12*r0^2 - 128*r0*r1*w^2 - 32*r0*r1*w + 96*r0*r1 - 128*r0*r2*w^2 - 32*r0*r2*w + 96*r0*r2 - 8*r1^2*w^2 - 12*r1^2 - 128*r1*r2*w^2 - 32*r1*r2*w + 96*r1*r2 - 8*r2^2*w^2 - 12*r2^2

def bfP3 (s m w r0 r1 r2 : ℝ) : ℝ :=
  8*m*r0*r1*r2*w - 48*r0^2*r1^2*r2^2*s^6*w^2 + 16*r0^2*r1^2*r2^2*s^6 + 96*r0^2*r1^2*r2*s^4*w^2 - 32*r0^2*r1^2*r2*s^4 - 32*r0^2*r1^2*s^2*w^2 + 24*r0^2*r1^2*s^2 + 96*r0^2*r1*r2^2*s^4*w^2 - 32*r0^2*r1*r2^2*s^4 - 192*r0^2*r1*r2*s^2*w^2 + 64*r0^2*r1*r2*s^2 + 64*r0^2*r1*w^2 - 48*r0^2*r1 - 32*r0^2*r2^2*s^2*w^2 + 24*r0^2*r2^2*s^2 + 64*r0^2*r2*w^2 - 48*r0^2*r2 + 96*r0*r1^2*r2^2*s^4*w^2 - 32*r0*r1^2*r2^2*s^4 - 192*r0*r1^2*r2*s^2*w^2 + 64*r0*r1^2*r2*s^2 + 64*r0*r1^2*w^2 - 48*r0*r1^2 - 192*r0*r1*r2^2*s^2*w^2 + 64*r0*r1*r2^2*s^2 + 384*r0*r1*r2*w^2 + 32*r0*r1*r2*w - 128*r0*r1*r2 + 64*r0*r2^2*w^2 - 48*r0*r2^2 - 32*r1^2*r2^2*s^2*w^2 + 24*r1^2*r2^2*s^2 + 64*r1^2*r2*w^2 - 48*r1^2*r2 + 64*r1*r2^2*w^2 - 48*r1*r2^2

def bfE4 (s m w r0 r1 r2 t0 t1 t2 : ℝ) : ℝ :=
  8 * (m * w + m + 2 * w ^ 2 + 4 * w + 3) * (t0 + t1 + t2) + bfP2 m w r0 r1 r2 + s ^ 2 * bfP3 s m w r0 r1 r2

def bfD0 (m w : ℝ) : ℝ := m^2 - 4*m*w^2 - 8*m*w + 12*m - 20*w^2 - 32*w + 52

def bfD2 (m w : ℝ) : ℝ := 2 * w ^ 2 + (m + 4) * w + (m + 3)

def bfA (m w : ℝ) : ℝ := -(m * w + 16 * w ^ 2 + 4 * w - 12) / 16

def bfB (m w : ℝ) : ℝ := (m * w - 2 * m + 20 * w ^ 2 + 4 * w - 24) / 24

theorem bf_disp (m : ℝ) (k : Fin 3 → ℝ) (w : ℝ) :
    dispersion m k w = bfP m w (1 - Real.cos (k 0 / 2)) (1 - Real.cos (k 1 / 2)) (1 - Real.cos (k 2 / 2)) := by
  have hc : ∀ x : ℝ, Real.cos x = 2 * Real.cos (x / 2) ^ 2 - 1 := by
    intro x
    have h := Real.cos_two_mul (x / 2)
    rw [show 2 * (x / 2) = x by ring] at h
    exact h
  have hs : ∀ x : ℝ, Real.sin x = 2 * Real.sin (x / 2) * Real.cos (x / 2) := by
    intro x
    have h := Real.sin_two_mul (x / 2)
    rw [show 2 * (x / 2) = x by ring] at h
    exact h
  have h0 := Real.sin_sq_add_cos_sq (k 0 / 2)
  have h1 := Real.sin_sq_add_cos_sq (k 1 / 2)
  have h2 := Real.sin_sq_add_cos_sq (k 2 / 2)
  unfold dispersion cosProd cosSum A0 A1 A2 bfP
  rw [hc (k 0), hc (k 1), hc (k 2), hs (k 0), hs (k 1), hs (k 2)]
  linear_combination (4 * w * (Real.cos (k 1 / 2) * Real.cos (k 2 / 2)) + 2 * Real.cos (k 0 / 2)) ^ 2 * h0 +
    (4 * w * (Real.cos (k 0 / 2) * Real.cos (k 2 / 2)) + 2 * Real.cos (k 1 / 2)) ^ 2 * h1 +
    (4 * w * (Real.cos (k 0 / 2) * Real.cos (k 1 / 2)) + 2 * Real.cos (k 2 / 2)) ^ 2 * h2

theorem bf_alg (s m w n0 n1 n2 x0 x1 x2 r0 r1 r2 t0 t1 t2 : ℝ) (hn : n0 ^ 2 + n1 ^ 2 + n2 ^ 2 = 1)
    (hx0 : x0 = s ^ 2 * r0) (hx1 : x1 = s ^ 2 * r1) (hx2 : x2 = s ^ 2 * r2)
    (hr0 : r0 = n0 ^ 2 / 8 + s ^ 2 * t0) (hr1 : r1 = n1 ^ 2 / 8 + s ^ 2 * t1) (hr2 : r2 = n2 ^ 2 / 8 + s ^ 2 * t2) :
    bfP m w x0 x1 x2 - bfD0 m w - s ^ 2 * bfD2 m w = s ^ 4 * bfE4 s m w r0 r1 r2 t0 t1 t2 := by
  subst hx0 hx1 hx2
  unfold bfP bfD0 bfD2 bfE4 bfP2 bfP3
  linear_combination (8*m*s^2*w + 8*m*s^2 + 16*s^2*w^2 + 32*s^2*w + 24*s^2) * hr0 + (8*m*s^2*w + 8*m*s^2 + 16*s^2*w^2 + 32*s^2*w + 24*s^2) * hr1 + (8*m*s^2*w + 8*m*s^2 + 16*s^2*w^2 + 32*s^2*w + 24*s^2) * hr2 + (m*s^2*w + m*s^2 + 2*s^2*w^2 + 4*s^2*w + 3*s^2) * hn

theorem bf_val (m w n0 n1 n2 : ℝ) (hn : n0 ^ 2 + n1 ^ 2 + n2 ^ 2 = 1) :
    bfE4 0 m w (n0 ^ 2 / 8) (n1 ^ 2 / 8) (n2 ^ 2 / 8) (-n0 ^ 4 / 384) (-n1 ^ 4 / 384) (-n2 ^ 4 / 384) =
      bfA m w + bfB m w * (n0 ^ 4 + n1 ^ 4 + n2 ^ 4) := by
  unfold bfE4 bfP2 bfA bfB
  linear_combination (-m*n0^2*w/16 - m*n1^2*w/16 - m*n2^2*w/16 - m*w/16 - n0^2*w^2 - n0^2*w/4 + 3*n0^2/4 - n1^2*w^2 - n1^2*w/4 + 3*n1^2/4 - n2^2*w^2 - n2^2*w/4 + 3*n2^2/4 - w^2 - w/4 + 3/4) * hn

theorem bf_r_lim (c : ℝ) : Tendsto (fun s : ℝ => (1 - Real.cos (s * c / 2)) / s ^ 2) (𝓝[>] 0) (𝓝 (c ^ 2 / 8)) := by
  refine bd_lim_eq (((lt_r_lim (c / 2)).const_mul 2).congr (fun s => ?_)) (by ring)
  rw [lt_al_eq, show s * (c / 2) = s * c / 2 by ring]
  ring

theorem bf_t_lim (c : ℝ) :
    Tendsto (fun s : ℝ => (1 - Real.cos (s * c / 2) - s ^ 2 * c ^ 2 / 8) / s ^ 4) (𝓝[>] 0) (𝓝 (-c ^ 4 / 384)) := by
  refine bd_lim_eq (((lt_t_lim (c / 2)).const_mul 2).congr (fun s => ?_)) (by ring)
  rw [lt_al_eq, show s * (c / 2) = s * c / 2 by ring]
  ring

theorem bf_lim3 {f : ℝ → ℝ → ℝ → ℝ} (hf : Continuous (fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2))
    {g0 g1 g2 : ℝ → ℝ} {x0 x1 x2 : ℝ} (h0 : Tendsto g0 (𝓝[>] 0) (𝓝 x0)) (h1 : Tendsto g1 (𝓝[>] 0) (𝓝 x1))
    (h2 : Tendsto g2 (𝓝[>] 0) (𝓝 x2)) :
    Tendsto (fun s => f (g0 s) (g1 s) (g2 s)) (𝓝[>] 0) (𝓝 (f x0 x1 x2)) :=
  (hf.tendsto (x0, x1, x2)).comp (h0.prodMk_nhds (h1.prodMk_nhds h2))

theorem bf_D4_lim (m w : ℝ) (n : Fin 3 → ℝ) (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) :
    Tendsto (fun s : ℝ => (dispersion m (fun a => s * n a) w - bfD0 m w - s ^ 2 * bfD2 m w) / s ^ 4) (𝓝[>] 0)
      (𝓝 (bfA m w + bfB m w * (n 0 ^ 4 + n 1 ^ 4 + n 2 ^ 4))) := by
  have hs : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have P1 := (((bf_t_lim (n 0)).add (bf_t_lim (n 1))).add (bf_t_lim (n 2))).const_mul (8 * (m * w + m + 2 * w ^ 2 + 4 * w + 3))
  have P2 := bf_lim3 (f := fun r0 r1 r2 => bfP2 m w r0 r1 r2) (by simp only [bfP2]; fun_prop)
    (bf_r_lim (n 0)) (bf_r_lim (n 1)) (bf_r_lim (n 2))
  have P3 := lt_s2.mul (lt_lim4 (f := fun s r0 r1 r2 => bfP3 s m w r0 r1 r2) (by simp only [bfP3]; fun_prop) hs
    (bf_r_lim (n 0)) (bf_r_lim (n 1)) (bf_r_lim (n 2)))
  have L := (P1.add P2).add P3
  refine bd_lim_eq (L.congr' ?_) ?_
  · filter_upwards [self_mem_nhdsWithin] with s hs'
    have hs0 : s ≠ 0 := ne_of_gt (Set.mem_Ioi.1 hs')
    have hD : dispersion m (fun a => s * n a) w = bfP m w (1 - Real.cos (s * n 0 / 2)) (1 - Real.cos (s * n 1 / 2)) (1 - Real.cos (s * n 2 / 2)) := bf_disp _ _ _
    have key := bf_alg s m w (n 0) (n 1) (n 2) (1 - Real.cos (s * n 0 / 2)) (1 - Real.cos (s * n 1 / 2)) (1 - Real.cos (s * n 2 / 2)) ((1 - Real.cos (s * n 0 / 2)) / s ^ 2) ((1 - Real.cos (s * n 1 / 2)) / s ^ 2) ((1 - Real.cos (s * n 2 / 2)) / s ^ 2) (((1 - Real.cos (s * n 0 / 2)) - s ^ 2 * n 0 ^ 2 / 8) / s ^ 4) (((1 - Real.cos (s * n 1 / 2)) - s ^ 2 * n 1 ^ 2 / 8) / s ^ 4) (((1 - Real.cos (s * n 2 / 2)) - s ^ 2 * n 2 ^ 2 / 8) / s ^ 4) hn
      (by field_simp) (by field_simp) (by field_simp) (by field_simp; ring) (by field_simp; ring) (by field_simp; ring)
    rw [hD, key, mul_div_cancel_left₀ _ (pow_ne_zero 4 hs0)]
    unfold bfE4
    rfl
  · rw [← bf_val m w (n 0) (n 1) (n 2) hn]
    unfold bfE4
    ring

theorem bf_D2_lim (m w : ℝ) (n : Fin 3 → ℝ) (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) :
    Tendsto (fun s : ℝ => (dispersion m (fun a => s * n a) w - bfD0 m w) / s ^ 2) (𝓝[>] 0) (𝓝 (bfD2 m w)) := by
  have L := (lt_s2.mul (bf_D4_lim m w n hn)).const_add (bfD2 m w)
  refine bd_lim_eq (L.congr' ?_) (by ring)
  filter_upwards [self_mem_nhdsWithin] with s hs'
  have hs0 : s ≠ 0 := ne_of_gt (Set.mem_Ioi.1 hs')
  field_simp
  ring

theorem bf_qa_lim (m : ℝ) (n : Fin 3 → ℝ) (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) :
    Tendsto (fun s : ℝ => (qa m (fun a => s * n a) - (-20 - 4 * m)) / s ^ 2) (𝓝[>] 0) (𝓝 2) := by
  have L := ((bd_sig n).const_mul (-4)).add ((bd_a2 n).const_mul 16)
  refine bd_lim_eq (L.congr' (Eventually.of_forall (fun s => ?_))) (by rw [hn]; ring)
  simp only [qa, bdSA2]
  ring

theorem bf_qb_lim (m : ℝ) (n : Fin 3 → ℝ) (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) :
    Tendsto (fun s : ℝ => (qb m (fun a => s * n a) - (-32 - 8 * m)) / s ^ 2) (𝓝[>] 0) (𝓝 (m + 4)) := by
  have L := (((bd_pi n).const_mul (-(8 * m + 32))).sub (((bd_sig n).mul (bd_pi1 n)).const_mul 8)).add
    ((bd_as n).const_mul 8)
  refine bd_lim_eq (L.congr' (Eventually.of_forall (fun s => ?_))) (by rw [hn]; ring)
  simp only [qb, bdSAS]
  ring

theorem bf_qa0 (m : ℝ) (n : Fin 3 → ℝ) : Tendsto (fun s : ℝ => qa m (fun a => s * n a)) (𝓝[>] 0) (𝓝 (-20 - 4 * m)) := by
  have h : Continuous (fun s : ℝ => qa m (fun a => s * n a)) := by
    simp only [qa, cosSum, A0, A1, A2]
    fun_prop
  refine bd_lim_eq ((h.tendsto 0).mono_left nhdsWithin_le_nhds) ?_
  show qa m (fun a => 0 * n a) = _
  rw [bd_zero, qa_axis_zero]

theorem bf_qb0 (m : ℝ) (n : Fin 3 → ℝ) : Tendsto (fun s : ℝ => qb m (fun a => s * n a)) (𝓝[>] 0) (𝓝 (-32 - 8 * m)) := by
  have h : Continuous (fun s : ℝ => qb m (fun a => s * n a)) := by
    simp only [qb, cosSum, cosProd, A0, A1, A2]
    fun_prop
  refine bd_lim_eq ((h.tendsto 0).mono_left nhdsWithin_le_nhds) ?_
  show qb m (fun a => 0 * n a) = _
  rw [bd_zero, qb_axis_zero]

theorem bf_qc0 (m : ℝ) (n : Fin 3 → ℝ) : Tendsto (fun s : ℝ => qc m (fun a => s * n a)) (𝓝[>] 0) (𝓝 ((m + 6) ^ 2 + 16)) := by
  have h : Continuous (fun s : ℝ => qc m (fun a => s * n a)) := by
    simp only [qc, cosSum, cosProd]
    fun_prop
  refine bd_lim_eq ((h.tendsto 0).mono_left nhdsWithin_le_nhds) ?_
  show qc m (fun a => 0 * n a) = _
  rw [bd_zero, qc_axis_zero]

theorem bf_upper (m : ℝ) (hm : 0 < m) (n : Fin 3 → ℝ) :
    Tendsto (fun s : ℝ => upperRoot m (fun a => s * n a)) (𝓝[>] 0) (𝓝 (u0 m)) := by
  have L := (((bf_qb0 m n).neg.sub ((((bf_qb0 m n).pow 2).sub (((bf_qa0 m n).const_mul 4).mul (bf_qc0 m n))).sqrt)).div
    ((bf_qa0 m n).const_mul 2) (by nlinarith))
  unfold upperRoot
  refine bd_lim_eq L ?_
  unfold u0 upperRoot
  rw [qa_axis_zero, qb_axis_zero, qc_axis_zero]

theorem bf_cosh (m : ℝ) (hm : 0 < m) (k : Fin 3 → ℝ) : upperRoot m k = Real.cosh (2 * waveRate m k / 2) := by
  obtain ⟨-, hu, -⟩ := factors_explicit m (by linarith) k
  have hupos : 0 < upperRoot m k := by linarith
  obtain ⟨-, hcosh, -, -⟩ := rate_spec (upperRoot m k) (by rw [abs_of_pos hupos]; exact hu)
  rw [abs_of_pos hupos] at hcosh
  rw [mul_div_cancel_left₀ _ (two_ne_zero)]
  exact hcosh.symm

theorem bf_E_lim (m : ℝ) (hm : 0 < m) (n : Fin 3 → ℝ) :
    Tendsto (fun s : ℝ => 2 * waveRate m (fun a => s * n a)) (𝓝[>] 0) (𝓝 (2 * rate (u0 m))) := by
  have hu1 := u0_gt_one m hm
  have hne : |u0 m| + Real.sqrt (u0 m ^ 2 - 1) ≠ 0 := by
    have := Real.sqrt_nonneg (u0 m ^ 2 - 1)
    rw [abs_of_pos (by linarith)]
    exact ne_of_gt (by linarith)
  have hlog : ContinuousAt (fun r : ℝ => Real.log (|r| + Real.sqrt (r ^ 2 - 1))) (u0 m) :=
    ContinuousAt.log ((continuous_abs.add (Real.continuous_sqrt.comp ((continuous_pow 2).sub continuous_const))).continuousAt) hne
  have hc : ContinuousAt (fun r : ℝ => 2 * Real.log (|r| + Real.sqrt (r ^ 2 - 1))) (u0 m) := continuousAt_const.mul hlog
  exact hc.tendsto.comp (bf_upper m hm n)

def bodyK (m : ℝ) : ℝ :=
  -4 * (2 * rate (u0 m)) * bfB m (u0 m) / ((2 * (-20 - 4 * m) * u0 m + (-32 - 8 * m)) * Real.sinh (2 * rate (u0 m) / 2))

theorem bf_bracket (D1 D2 A1 A2 B1 B2 U1 U2 u s : ℝ)
    (h1 : (U1 - u) * (A1 * (U1 + u) + B1) = -D1) (h2 : (U2 - u) * (A2 * (U2 + u) + B2) = -D2)
    (hden : (A1 * (U1 + u) + B1) * (A2 * (U2 + u) + B2) - D2 * A2 ≠ 0) (hs : s ≠ 0) :
    (-((D1 - D2) / s ^ 4) * (A2 * (U2 + u) + B2) + D2 / s ^ 2 * ((A1 - A2) / s ^ 2 * (U1 + u) + (B1 - B2) / s ^ 2)) /
      ((A1 * (U1 + u) + B1) * (A2 * (U2 + u) + B2) - D2 * A2) = (U1 - U2) / s ^ 4 := by
  have key : -(D1 - D2) * (A2 * (U2 + u) + B2) + D2 * ((A1 - A2) * (U1 + u) + (B1 - B2)) =
      (U1 - U2) * ((A1 * (U1 + u) + B1) * (A2 * (U2 + u) + B2) - D2 * A2) := by
    linear_combination (-(A2 * (U2 + u) + B2)) * h1 + (A1 * (U1 + u) + B1) * h2
  have e : -((D1 - D2) / s ^ 4) * (A2 * (U2 + u) + B2) + D2 / s ^ 2 * ((A1 - A2) / s ^ 2 * (U1 + u) + (B1 - B2) / s ^ 2) =
      (-(D1 - D2) * (A2 * (U2 + u) + B2) + D2 * ((A1 - A2) * (U1 + u) + (B1 - B2))) / s ^ 4 := by
    field_simp
  rw [e, key, div_div, mul_div_mul_right _ _ hden]

theorem bf_Epart (E1 E2 s : ℝ) (hSh : Real.sinh ((E1 + E2) / 4) ≠ 0) (hG : lgSh ((E1 - E2) / 4) ≠ 0) (hs : s ≠ 0) :
    (E1 ^ 2 - E2 ^ 2) / s ^ 4 = (Real.cosh (E1 / 2) - Real.cosh (E2 / 2)) / s ^ 4 *
      ((E1 + E2) * 4 / (2 * Real.sinh ((E1 + E2) / 4) * lgSh ((E1 - E2) / 4))) := by
  rw [lt_cosh_sub, show (E1 / 2 + E2 / 2) / 2 = (E1 + E2) / 4 by ring, show (E1 / 2 - E2 / 2) / 2 = (E1 - E2) / 4 by ring,
    lg_sh_mul ((E1 - E2) / 4)]
  generalize Real.sinh ((E1 + E2) / 4) = Sh at *
  generalize lgSh ((E1 - E2) / 4) = G at *
  field_simp
  ring

theorem bf_root (m : ℝ) (hm : 0 < m) (k : Fin 3 → ℝ) :
    (upperRoot m k - u0 m) * (qa m k * (upperRoot m k + u0 m) + qb m k) = -dispersion m k (u0 m) := by
  have h := root_zero m (by linarith) k
  rw [disp_eq] at h
  rw [disp_eq]
  linear_combination h

theorem bf_D0 (m : ℝ) (hm : 0 < m) : bfD0 m (u0 m) = 0 := by
  have h0 := root_zero m (by linarith) ![0, 0, 0]
  rw [disp_eq, qa_axis_zero, qb_axis_zero, qc_axis_zero] at h0
  unfold bfD0
  rw [← h0]
  unfold u0
  ring

theorem body_four (m : ℝ) (hm : 0 < m) (n n' : Fin 3 → ℝ) (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1)
    (hn' : n' 0 ^ 2 + n' 1 ^ 2 + n' 2 ^ 2 = 1) :
    Tendsto (fun s : ℝ => ((2 * waveRate m (fun a => s * n a)) ^ 2 - (2 * waveRate m (fun a => s * n' a)) ^ 2) / s ^ 4) (𝓝[>] 0) (𝓝 (bodyK m * ((n 0 ^ 4 + n 1 ^ 4 + n 2 ^ 4) - (n' 0 ^ 4 + n' 1 ^ 4 + n' 2 ^ 4)))) := by
  have hu1 := u0_gt_one m hm
  have hs : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hDd : Tendsto (fun s : ℝ => (dispersion m (fun a => s * n a) (u0 m) - dispersion m (fun a => s * n' a) (u0 m)) / s ^ 4) (𝓝[>] 0)
      (𝓝 ((bfA m (u0 m) + bfB m (u0 m) * (n 0 ^ 4 + n 1 ^ 4 + n 2 ^ 4)) - (bfA m (u0 m) + bfB m (u0 m) * (n' 0 ^ 4 + n' 1 ^ 4 + n' 2 ^ 4)))) := by
    refine ((bf_D4_lim m (u0 m) n hn).sub (bf_D4_lim m (u0 m) n' hn')).congr (fun s => ?_)
    ring
  have hD2s : Tendsto (fun s : ℝ => dispersion m (fun a => s * n' a) (u0 m) / s ^ 2) (𝓝[>] 0) (𝓝 (bfD2 m (u0 m))) := by
    refine (bf_D2_lim m (u0 m) n' hn').congr (fun s => ?_)
    rw [bf_D0 m hm, sub_zero]
  have hDk2 : Tendsto (fun s : ℝ => dispersion m (fun a => s * n' a) (u0 m)) (𝓝[>] 0) (𝓝 (bfD2 m (u0 m) * 0)) := by
    refine (hD2s.mul lt_s2).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs'
    have hs0 : s ≠ 0 := ne_of_gt (Set.mem_Ioi.1 hs')
    field_simp
  have hAd : Tendsto (fun s : ℝ => (qa m (fun a => s * n a) - qa m (fun a => s * n' a)) / s ^ 2) (𝓝[>] 0) (𝓝 (2 - 2)) := by
    refine ((bf_qa_lim m n hn).sub (bf_qa_lim m n' hn')).congr (fun s => ?_)
    ring
  have hBd : Tendsto (fun s : ℝ => (qb m (fun a => s * n a) - qb m (fun a => s * n' a)) / s ^ 2) (𝓝[>] 0) (𝓝 ((m + 4) - (m + 4))) := by
    refine ((bf_qb_lim m n hn).sub (bf_qb_lim m n' hn')).congr (fun s => ?_)
    ring
  have hU1 := bf_upper m hm n
  have hU2 := bf_upper m hm n'
  have hQ1 := ((bf_qa0 m n).mul (hU1.add_const (u0 m))).add (bf_qb0 m n)
  have hQ2 := ((bf_qa0 m n').mul (hU2.add_const (u0 m))).add (bf_qb0 m n')
  have hden := (hQ1.mul hQ2).sub (hDk2.mul (bf_qa0 m n'))
  have hP0 : (-20 - 4 * m) * (u0 m + u0 m) + (-32 - 8 * m) < 0 := by nlinarith
  have hE1 := bf_E_lim m hm n
  have hE2 := bf_E_lim m hm n'
  have hr0 : 0 < rate (u0 m) := by
    obtain ⟨h0, hc, -, -⟩ := rate_spec (u0 m) (by rw [abs_of_pos (by linarith)]; linarith)
    rcases h0.lt_or_eq with h | h
    · exact h
    · exfalso
      rw [← h, Real.cosh_zero, abs_of_pos (by linarith)] at hc
      linarith
  have hSh := (Real.continuous_sinh.tendsto _).comp ((hE1.add hE2).div_const 4)
  have hShpos : 0 < Real.sinh ((2 * rate (u0 m) + 2 * rate (u0 m)) / 4) := Real.sinh_pos_iff.2 (by linarith)
  have hG := lg_sh_lim.comp (bd_lim_eq ((hE1.sub hE2).div_const 4) (by ring))
  have hFac := ((hE1.add hE2).mul_const 4).div ((hSh.const_mul 2).mul hG) (by positivity)
  have L := ((((hDd.neg.mul hQ2).add (hD2s.mul ((hAd.mul (hU1.add_const (u0 m))).add hBd))).div hden
    (by nlinarith)).mul hFac)
  refine bd_lim_eq (L.congr' ?_) ?_
  · have ev1 := hden.eventually (lt_mem_nhds (show (0 : ℝ) <
      ((-20 - 4 * m) * (u0 m + u0 m) + (-32 - 8 * m)) * ((-20 - 4 * m) * (u0 m + u0 m) + (-32 - 8 * m)) -
        bfD2 m (u0 m) * 0 * (-20 - 4 * m) by nlinarith))
    have ev2 := hSh.eventually (lt_mem_nhds hShpos)
    have ev3 := hG.eventually (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
    filter_upwards [self_mem_nhdsWithin, ev1, ev2, ev3] with s hs' h1 h2 h3
    have hs0 : s ≠ 0 := ne_of_gt (Set.mem_Ioi.1 hs')
    simp only [Function.comp_apply, Pi.div_apply] at h1 h2 h3 ⊢
    rw [bf_Epart _ _ s h2.ne' h3.ne' hs0, ← bf_cosh m hm, ← bf_cosh m hm,
      ← bf_bracket _ _ _ _ _ _ _ _ (u0 m) s (bf_root m hm _) (bf_root m hm _) h1.ne' hs0]
  · unfold bodyK
    rw [show (2 * rate (u0 m) + 2 * rate (u0 m)) / 4 = 2 * rate (u0 m) / 2 by ring]
    have hsh : Real.sinh (2 * rate (u0 m) / 2) ≠ 0 := by
      rw [show 2 * rate (u0 m) / 2 = (2 * rate (u0 m) + 2 * rate (u0 m)) / 4 by ring]
      exact hShpos.ne'
    have eP : (-20 - 4 * m) * (u0 m + u0 m) + (-32 - 8 * m) = 2 * (-20 - 4 * m) * u0 m + (-32 - 8 * m) := by ring
    rw [eP]
    have hP0' : 2 * (-20 - 4 * m) * u0 m + (-32 - 8 * m) ≠ 0 := by nlinarith
    generalize 2 * (-20 - 4 * m) * u0 m + (-32 - 8 * m) = P at *
    generalize Real.sinh (2 * rate (u0 m) / 2) = Sh at *
    generalize bfA m (u0 m) = A at *
    generalize bfB m (u0 m) = B at *
    generalize bfD2 m (u0 m) = D at *
    field_simp
    ring

def bfq (z : ℝ) : ℝ := z ^ 4 + 11 * z ^ 3 - 5 * z ^ 2 - 9 * z - 10

theorem bf_u0_z (m : ℝ) (hm : 0 < m) :
    1 < Real.sqrt (9 + m) - 2 ∧ u0 m = ((Real.sqrt (9 + m) - 2) ^ 2 + 1) / (2 * (Real.sqrt (9 + m) - 2)) ∧
      m = ((Real.sqrt (9 + m) - 2) + 5) * ((Real.sqrt (9 + m) - 2) - 1) ∧
      rate (u0 m) = Real.log (Real.sqrt (9 + m) - 2) ∧
      Real.sinh (2 * rate (u0 m) / 2) = ((Real.sqrt (9 + m) - 2) ^ 2 - 1) / (2 * (Real.sqrt (9 + m) - 2)) := by
  obtain ⟨hz, hr⟩ := body_z m hm
  have hu1 := u0_gt_one m hm
  have hq2 : Real.sqrt (u0 m ^ 2 - 1) ^ 2 = u0 m ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hq0 : 0 < Real.sqrt (u0 m ^ 2 - 1) := Real.sqrt_pos.2 (by nlinarith)
  have hsh : Real.sinh (2 * rate (u0 m) / 2) = Real.sqrt (u0 m ^ 2 - 1) := by
    rw [mul_div_cancel_left₀ _ (two_ne_zero)]
    obtain ⟨h0, hc, -, -⟩ := rate_spec (u0 m) (by rw [abs_of_pos (by linarith)]; linarith)
    rw [abs_of_pos (by linarith)] at hc
    have hs2 := Real.cosh_sq_sub_sinh_sq (rate (u0 m))
    have hsn : 0 ≤ Real.sinh (rate (u0 m)) := Real.sinh_nonneg_iff.2 h0
    rw [← Real.sqrt_sq hsn]
    congr 1
    rw [hc] at hs2
    linarith
  have h92 : Real.sqrt (9 + m) ^ 2 = 9 + m := Real.sq_sqrt (by linarith)
  rw [← hz]
  have hz1 : 1 < u0 m + Real.sqrt (u0 m ^ 2 - 1) := by linarith
  have hz0 : u0 m + Real.sqrt (u0 m ^ 2 - 1) ≠ 0 := by linarith
  refine ⟨hz1, ?_, ?_, ?_, ?_⟩
  · field_simp
    nlinarith [hq2]
  · have : Real.sqrt (9 + m) = u0 m + Real.sqrt (u0 m ^ 2 - 1) + 2 := by linarith
    rw [this] at h92
    nlinarith [h92]
  · rw [hr]
  · rw [hsh]
    field_simp
    nlinarith [hq2]

theorem bodyK_z (m : ℝ) (hm : 0 < m) :
    bodyK m = Real.log (Real.sqrt (9 + m) - 2) * bfq (Real.sqrt (9 + m) - 2) /
      (12 * (Real.sqrt (9 + m) - 2) * ((Real.sqrt (9 + m) - 2) + 1) * ((Real.sqrt (9 + m) - 2) + 2) *
        ((Real.sqrt (9 + m) - 2) ^ 2 + 4 * (Real.sqrt (9 + m) - 2) + 1)) := by
  obtain ⟨hz1, hu, hmz, hr, hsh⟩ := bf_u0_z m hm
  unfold bodyK
  rw [hsh, hr, hu]
  generalize Real.sqrt (9 + m) - 2 = z at *
  subst hmz
  have hz0 : z ≠ 0 := by linarith
  have hlog : 0 < Real.log z := Real.log_pos hz1
  generalize Real.log z = Lz at *
  unfold bfB bfq
  have hA : (2 * (-20 - 4 * ((z + 5) * (z - 1))) * ((z ^ 2 + 1) / (2 * z)) + (-32 - 8 * ((z + 5) * (z - 1)))) *
      ((z ^ 2 - 1) / (2 * z)) ≠ 0 := by
    have h1 : 0 < (z ^ 2 - 1) / (2 * z) := div_pos (by nlinarith) (by linarith)
    have h2 : 0 < (z ^ 2 + 1) / (2 * z) := div_pos (by nlinarith) (by linarith)
    have h3 : (-20 - 4 * ((z + 5) * (z - 1))) < 0 := by nlinarith
    have h4 : 2 * (-20 - 4 * ((z + 5) * (z - 1))) * ((z ^ 2 + 1) / (2 * z)) + (-32 - 8 * ((z + 5) * (z - 1))) < 0 := by
      nlinarith
    exact (mul_neg_of_neg_of_pos h4 h1).ne
  have hB : 12 * z * (z + 1) * (z + 2) * (z ^ 2 + 4 * z + 1) ≠ 0 := by positivity
  rw [div_eq_div_iff hA hB]
  field_simp
  ring

theorem bf_z_bounds (m : ℝ) (hm : 0 < m) : 1 < Real.sqrt (9 + m) - 2 ∧ (Real.sqrt (9 + m) - 2 + 2) ^ 2 = 9 + m := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 9 + m by linarith)
  have h0 := Real.sqrt_nonneg (9 + m)
  refine ⟨by nlinarith, by rw [show Real.sqrt (9 + m) - 2 + 2 = Real.sqrt (9 + m) by ring, h]⟩

theorem bf_den_pos (z : ℝ) (hz : 1 < z) : 0 < 12 * z * (z + 1) * (z + 2) * (z ^ 2 + 4 * z + 1) := by positivity

theorem bodyK_neg (m : ℝ) (hm : 0 < m) (hm2 : m ≤ 2) : bodyK m < 0 := by
  rw [bodyK_z m hm]
  obtain ⟨hz1, hz2⟩ := bf_z_bounds m hm
  generalize Real.sqrt (9 + m) - 2 = z at *
  have hz43 : z ≤ 4 / 3 := by nlinarith
  have hq : bfq z < 0 := by
    unfold bfq
    nlinarith [mul_pos (by linarith : (0 : ℝ) < z - 1) (by linarith : (0 : ℝ) < z - 1)]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (Real.log_pos hz1) hq) (bf_den_pos z hz1)

theorem bodyK_pos (m : ℝ) (hm : 3 ≤ m) : 0 < bodyK m := by
  rw [bodyK_z m (by linarith)]
  obtain ⟨hz1, hz2⟩ := bf_z_bounds m (by linarith)
  generalize Real.sqrt (9 + m) - 2 = z at *
  have hz : 73 / 50 ≤ z := by nlinarith
  have hq : 0 < bfq z := by
    unfold bfq
    nlinarith [mul_pos (by linarith : (0 : ℝ) < z - 1) (by linarith : (0 : ℝ) < z - 1)]
  exact div_pos (mul_pos (Real.log_pos hz1) hq) (bf_den_pos z hz1)

end

end RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum
