import Mathlib
import RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum.BodyDir
import RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum.SixthThree

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum

open Filter Topology

noncomputable section

def ltG (c0 c1 c2 w : ℝ) : ℝ :=
  12*c0^2*c1^2*c2^2*w^2 - 4*c0^2*c1^2*c2^2 - 4*c0^2*c1^2*w^2 - 2*c0^2*c1^2 - 4*c0^2*c2^2*w^2 - 2*c0^2*c2^2 - 2*c0^2*w^2 + 11*c0^2 + 8*c0*c1*c2*w - 4*c1^2*c2^2*w^2 - 2*c1^2*c2^2 - 2*c1^2*w^2 + 11*c1^2 - 2*c2^2*w^2 + 11*c2^2 + 11*w^2 - 36

def ltR (a0 a1 a2 b : ℝ) : ℝ :=
  -12*a0*a1*a2*b - 8*a0*a1*a2 + 8*a0*a1*b + 2*a0*a1 + 8*a0*a2*b + 2*a0*a2 - 2*a0*b - 5*a0 + 8*a1*a2*b + 2*a1*a2 - 2*a1*b - 5*a1 - 2*a2*b - 5*a2 + 5*b - 8

def ltN (a0 a1 a2 b : ℝ) : ℝ := ltR a0 a1 a2 b ^ 2 - 64 * (1 - a0) * (1 - a1) * (1 - a2) * (1 + b)

def ltN2 (a0 a1 a2 b : ℝ) : ℝ :=
  25*a0^2 - 46*a0*a1 - 46*a0*a2 + 46*a0*b + 25*a1^2 - 46*a1*a2 + 46*a1*b + 25*a2^2 + 46*a2*b + 25*b^2

def ltN3 (a0 a1 a2 b : ℝ) : ℝ :=
  -20*a0^2*a1 - 20*a0^2*a2 + 20*a0^2*b - 20*a0*a1^2 + 132*a0*a1*a2 - 132*a0*a1*b - 20*a0*a2^2 - 132*a0*a2*b - 20*a0*b^2 - 20*a1^2*a2 + 20*a1^2*b - 20*a1*a2^2 - 132*a1*a2*b - 20*a1*b^2 + 20*a2^2*b - 20*a2*b^2

def ltN4 (s a0 a1 a2 b : ℝ) : ℝ :=
  144*a0^2*a1^2*a2^2*b^2*s^8 + 192*a0^2*a1^2*a2^2*b*s^6 + 64*a0^2*a1^2*a2^2*s^4 - 192*a0^2*a1^2*a2*b^2*s^6 - 176*a0^2*a1^2*a2*b*s^4 - 32*a0^2*a1^2*a2*s^2 + 64*a0^2*a1^2*b^2*s^4 + 32*a0^2*a1^2*b*s^2 + 4*a0^2*a1^2 - 192*a0^2*a1*a2^2*b^2*s^6 - 176*a0^2*a1*a2^2*b*s^4 - 32*a0^2*a1*a2^2*s^2 + 176*a0^2*a1*a2*b^2*s^4 + 216*a0^2*a1*a2*b*s^2 + 88*a0^2*a1*a2 - 32*a0^2*a1*b^2*s^2 - 88*a0^2*a1*b + 64*a0^2*a2^2*b^2*s^4 + 32*a0^2*a2^2*b*s^2 + 4*a0^2*a2^2 - 32*a0^2*a2*b^2*s^2 - 88*a0^2*a2*b + 4*a0^2*b^2 - 192*a0*a1^2*a2^2*b^2*s^6 - 176*a0*a1^2*a2^2*b*s^4 - 32*a0*a1^2*a2^2*s^2 + 176*a0*a1^2*a2*b^2*s^4 + 216*a0*a1^2*a2*b*s^2 + 88*a0*a1^2*a2 - 32*a0*a1^2*b^2*s^2 - 88*a0*a1^2*b + 176*a0*a1*a2^2*b^2*s^4 + 216*a0*a1*a2^2*b*s^2 + 88*a0*a1*a2^2 - 216*a0*a1*a2*b^2*s^2 - 88*a0*a1*a2*b + 88*a0*a1*b^2 - 32*a0*a2^2*b^2*s^2 - 88*a0*a2^2*b + 88*a0*a2*b^2 + 64*a1^2*a2^2*b^2*s^4 + 32*a1^2*a2^2*b*s^2 + 4*a1^2*a2^2 - 32*a1^2*a2*b^2*s^2 - 88*a1^2*a2*b + 4*a1^2*b^2 - 32*a1*a2^2*b^2*s^2 - 88*a1*a2^2*b + 88*a1*a2*b^2 + 4*a2^2*b^2

def ltB (n0 n1 n2 t0 t1 t2 tb : ℝ) : ℝ :=
  25*n0^2*t0/2 - 23*n0^2*t1/2 - 23*n0^2*t2/2 + 23*n0^2*tb/2 - 23*n1^2*t0/2 + 25*n1^2*t1/2 - 23*n1^2*t2/2 + 23*n1^2*tb/2 - 23*n2^2*t0/2 - 23*n2^2*t1/2 + 25*n2^2*t2/2 + 23*n2^2*tb/2 + 23*t0/2 + 23*t1/2 + 23*t2/2 + 25*tb/2

def ltE (s n0 n1 n2 r0 r1 r2 rb t0 t1 t2 tb u0 u1 u2 v : ℝ) : ℝ :=
  144 * (u0 + u1 + u2 - v) + ltB n0 n1 n2 t0 t1 t2 tb + s ^ 2 * ltN2 t0 t1 t2 tb + ltN3 r0 r1 r2 rb +
    s ^ 2 * ltN4 s r0 r1 r2 rb

theorem lt_disp_cos (k : Fin 3 → ℝ) (w : ℝ) :
    dispersion 0 k w = -4 * ltG (Real.cos (k 0 / 2)) (Real.cos (k 1 / 2)) (Real.cos (k 2 / 2)) w := by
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
  unfold dispersion cosProd cosSum A0 A1 A2 ltG
  rw [hc (k 0), hc (k 1), hc (k 2), hs (k 0), hs (k 1), hs (k 2)]
  linear_combination (4 * w * (Real.cos (k 1 / 2) * Real.cos (k 2 / 2)) + 2 * Real.cos (k 0 / 2)) ^ 2 * h0 +
    (4 * w * (Real.cos (k 0 / 2) * Real.cos (k 2 / 2)) + 2 * Real.cos (k 1 / 2)) ^ 2 * h1 +
    (4 * w * (Real.cos (k 0 / 2) * Real.cos (k 1 / 2)) + 2 * Real.cos (k 2 / 2)) ^ 2 * h2

theorem lt_N_eq (c0 c1 c2 w : ℝ) :
    ltG c0 c1 c2 w * (ltR (1 - c0 ^ 2) (1 - c1 ^ 2) (1 - c2 ^ 2) (w ^ 2 - 1) - 8 * c0 * c1 * c2 * w) =
      ltN (1 - c0 ^ 2) (1 - c1 ^ 2) (1 - c2 ^ 2) (w ^ 2 - 1) := by
  unfold ltG ltN ltR
  ring

theorem lt_N_deg (s r0 r1 r2 rb : ℝ) :
    ltN (s ^ 2 * r0) (s ^ 2 * r1) (s ^ 2 * r2) (s ^ 2 * rb) =
      s ^ 2 * (144 * (r0 + r1 + r2 - rb)) + s ^ 4 * ltN2 r0 r1 r2 rb + s ^ 6 * ltN3 r0 r1 r2 rb +
        s ^ 8 * ltN4 s r0 r1 r2 rb := by
  unfold ltN ltR ltN2 ltN3 ltN4
  ring

theorem lt_alg (s n0 n1 n2 x0 x1 x2 xb r0 r1 r2 rb t0 t1 t2 tb u0 u1 u2 v : ℝ)
    (hn : n0 ^ 2 + n1 ^ 2 + n2 ^ 2 = 1)
    (hx0 : x0 = s ^ 2 * r0) (hx1 : x1 = s ^ 2 * r1) (hx2 : x2 = s ^ 2 * r2) (hxb : xb = s ^ 2 * rb)
    (hr0 : r0 = n0 ^ 2 / 4 + s ^ 2 * t0) (hr1 : r1 = n1 ^ 2 / 4 + s ^ 2 * t1) (hr2 : r2 = n2 ^ 2 / 4 + s ^ 2 * t2)
    (hrb : rb = 1 / 4 + s ^ 2 * tb)
    (ht0 : t0 = -n0 ^ 4 / 48 + s ^ 2 * u0) (ht1 : t1 = -n1 ^ 4 / 48 + s ^ 2 * u1) (ht2 : t2 = -n2 ^ 4 / 48 + s ^ 2 * u2)
    (htb : tb = 1 / 48 + s ^ 2 * v) :
    ltN x0 x1 x2 xb = s ^ 6 * ltE s n0 n1 n2 r0 r1 r2 rb t0 t1 t2 tb u0 u1 u2 v := by
  subst hx0 hx1 hx2 hxb
  rw [lt_N_deg]
  unfold ltE ltB ltN2
  linear_combination (25*n0^2*s^4/4 - 23*n1^2*s^4/4 - 23*n2^2*s^4/4 + 25*r0*s^4 - 23*r1*s^4 - 23*r2*s^4 + 23*rb*s^4 + 25*s^6*t0 - 23*s^6*t1 - 23*s^6*t2 + 23*s^6*tb + 23*s^4/4 + 144*s^2) * hr0 + (-23*n0^2*s^4/4 + 25*n1^2*s^4/4 - 23*n2^2*s^4/4 - 23*r0*s^4 + 25*r1*s^4 - 23*r2*s^4 + 23*rb*s^4 - 23*s^6*t0 + 25*s^6*t1 - 23*s^6*t2 + 23*s^6*tb + 23*s^4/4 + 144*s^2) * hr1 +
    (-23*n0^2*s^4/4 - 23*n1^2*s^4/4 + 25*n2^2*s^4/4 - 23*r0*s^4 - 23*r1*s^4 + 25*r2*s^4 + 23*rb*s^4 - 23*s^6*t0 - 23*s^6*t1 + 25*s^6*t2 + 23*s^6*tb + 23*s^4/4 + 144*s^2) * hr2 + (23*n0^2*s^4/4 + 23*n1^2*s^4/4 + 23*n2^2*s^4/4 + 23*r0*s^4 + 23*r1*s^4 + 23*r2*s^4 + 25*rb*s^4 + 23*s^6*t0 + 23*s^6*t1 + 23*s^6*t2 + 25*s^6*tb + 25*s^4/4 - 144*s^2) * hrb +
    (144 * s ^ 4) * ht0 + (144 * s ^ 4) * ht1 + (144 * s ^ 4) * ht2 + (-144 * s ^ 4) * htb +
    (-23*n0^2*s^4/16 - 23*n1^2*s^4/16 - 23*n2^2*s^4/16 + 23*s^4/16 + 36*s^2) * hn

theorem lt_val (n0 n1 n2 : ℝ) (hn : n0 ^ 2 + n1 ^ 2 + n2 ^ 2 = 1) :
    ltE 0 n0 n1 n2 (n0 ^ 2 / 4) (n1 ^ 2 / 4) (n2 ^ 2 / 4) (1 / 4) (-n0 ^ 4 / 48) (-n1 ^ 4 / 48) (-n2 ^ 4 / 48) (1 / 48)
      (n0 ^ 6 / 1440) (n1 ^ 6 / 1440) (n2 ^ 6 / 1440) (1 / 1440) = -3 / 5 * (1 - (n0 ^ 6 + n1 ^ 6 + n2 ^ 6)) := by
  unfold ltE ltB ltN3
  linear_combination (-73*n0^4/96 + 11*n0^2*n1^2/16 + 11*n0^2*n2^2/16 - 11*n0^2/16 - 73*n1^4/96 + 11*n1^2*n2^2/16 - 11*n1^2/16 - 73*n2^4/96 - 11*n2^2/16 - 73/96) * hn

def ltAl (c s : ℝ) : ℝ := 1 - Real.cos (s * c / 2) ^ 2

def ltBe (s : ℝ) : ℝ := Real.cosh (s / 2) ^ 2 - 1

theorem lt_al_eq (c s : ℝ) : ltAl c s = (1 - Real.cos (s * c)) / 2 := by
  unfold ltAl
  have h := Real.cos_two_mul (s * c / 2)
  rw [show 2 * (s * c / 2) = s * c by ring] at h
  rw [h]
  ring

theorem lt_be_eq (s : ℝ) : ltBe s = (Real.cosh s - 1) / 2 := by
  unfold ltBe
  have h1 := Real.cosh_two_mul (s / 2)
  rw [show 2 * (s / 2) = s by ring] at h1
  have h2 := Real.cosh_sq_sub_sinh_sq (s / 2)
  linear_combination (-1 / 2 : ℝ) * h1 + (1 / 2 : ℝ) * h2

theorem lt_u_lim (c : ℝ) :
    Tendsto (fun s : ℝ => (ltAl c s - s ^ 2 * c ^ 2 / 4 + s ^ 4 * c ^ 4 / 48) / s ^ 6) (𝓝[>] 0) (𝓝 (c ^ 6 / 1440)) := by
  have hy : ∀ᶠ s in 𝓝[>] (0 : ℝ), (s * c) ^ 2 ≤ 1 := by
    have h : Continuous (fun s : ℝ => (s * c) ^ 2) := by fun_prop
    have h0 : (fun s : ℝ => (s * c) ^ 2) 0 < 1 := by simp
    exact nhdsWithin_le_nhds ((h.tendsto 0).eventually (eventually_le_nhds h0))
  have hlo : Tendsto (fun s : ℝ => c ^ 6 / 1440 - s ^ 2 * c ^ 8 / 80640 + s ^ 4 * c ^ 10 / 7257600 -
      s ^ 6 * c ^ 12 / 958003200) (𝓝[>] 0) (𝓝 (c ^ 6 / 1440)) := by
    have h : Continuous (fun s : ℝ => c ^ 6 / 1440 - s ^ 2 * c ^ 8 / 80640 + s ^ 4 * c ^ 10 / 7257600 -
        s ^ 6 * c ^ 12 / 958003200) := by fun_prop
    refine bd_lim_eq ((h.tendsto 0).mono_left nhdsWithin_le_nhds) ?_
    simp
  have hhi : Tendsto (fun s : ℝ => c ^ 6 / 1440 - s ^ 2 * c ^ 8 / 80640 + s ^ 4 * c ^ 10 / 7257600) (𝓝[>] 0)
      (𝓝 (c ^ 6 / 1440)) := by
    have h : Continuous (fun s : ℝ => c ^ 6 / 1440 - s ^ 2 * c ^ 8 / 80640 + s ^ 4 * c ^ 10 / 7257600) := by fun_prop
    refine bd_lim_eq ((h.tendsto 0).mono_left nhdsWithin_le_nhds) ?_
    simp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [hy, self_mem_nhdsWithin] with s hy hs
    have hs6 : 0 < s ^ 6 := by have := Set.mem_Ioi.1 hs; positivity
    rw [le_div_iff₀ hs6, lt_al_eq]
    have hb := axCos_upper (s * c) hy
    have e : (c ^ 6 / 1440 - s ^ 2 * c ^ 8 / 80640 + s ^ 4 * c ^ 10 / 7257600 - s ^ 6 * c ^ 12 / 958003200) * s ^ 6 =
        (1 - axCosHi ((s * c) ^ 2)) / 2 - s ^ 2 * c ^ 2 / 4 + s ^ 4 * c ^ 4 / 48 := by
      unfold axCosHi axCosLo
      ring
    rw [e]
    linarith
  · filter_upwards [hy, self_mem_nhdsWithin] with s hy hs
    have hs6 : 0 < s ^ 6 := by have := Set.mem_Ioi.1 hs; positivity
    rw [div_le_iff₀ hs6, lt_al_eq]
    have hb := axCos_lower (s * c) hy
    have e : (c ^ 6 / 1440 - s ^ 2 * c ^ 8 / 80640 + s ^ 4 * c ^ 10 / 7257600) * s ^ 6 =
        (1 - axCosLo ((s * c) ^ 2)) / 2 - s ^ 2 * c ^ 2 / 4 + s ^ 4 * c ^ 4 / 48 := by
      unfold axCosLo
      ring
    rw [e]
    linarith

theorem lt_v_lim :
    Tendsto (fun s : ℝ => (ltBe s - s ^ 2 / 4 - s ^ 4 / 48) / s ^ 6) (𝓝[>] 0) (𝓝 (1 / 1440)) := by
  have h1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Set.Ioc (0 : ℝ) 1 := Ioc_mem_nhdsGT (by norm_num)
  have hlo : Tendsto (fun s : ℝ => 1 / 1440 + s ^ 2 / 80640) (𝓝[>] 0) (𝓝 (1 / 1440)) := by
    have h : Continuous (fun s : ℝ => 1 / 1440 + s ^ 2 / 80640) := by fun_prop
    refine bd_lim_eq ((h.tendsto 0).mono_left nhdsWithin_le_nhds) ?_
    simp
  have hhi : Tendsto (fun s : ℝ => 1 / 1440 + s ^ 2 / 80640 + 11 * s ^ 4 / 72576000) (𝓝[>] 0) (𝓝 (1 / 1440)) := by
    have h : Continuous (fun s : ℝ => 1 / 1440 + s ^ 2 / 80640 + 11 * s ^ 4 / 72576000) := by fun_prop
    refine bd_lim_eq ((h.tendsto 0).mono_left nhdsWithin_le_nhds) ?_
    simp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [h1] with s hs
    have hs6 : 0 < s ^ 6 := by have := hs.1; positivity
    rw [le_div_iff₀ hs6, lt_be_eq]
    have hb := axCosh_lower s
    have e : (1 / 1440 + s ^ 2 / 80640) * s ^ 6 = (axCoshLo (s ^ 2) - 1) / 2 - s ^ 2 / 4 - s ^ 4 / 48 := by
      unfold axCoshLo
      ring
    rw [e]
    linarith
  · filter_upwards [h1] with s hs
    have hs6 : 0 < s ^ 6 := by have := hs.1; positivity
    rw [div_le_iff₀ hs6, lt_be_eq]
    have hb := axCosh_upper s (by rw [abs_of_pos hs.1]; exact hs.2)
    have e : (1 / 1440 + s ^ 2 / 80640 + 11 * s ^ 4 / 72576000) * s ^ 6 =
        (axCoshHi (s ^ 2) - 1) / 2 - s ^ 2 / 4 - s ^ 4 / 48 := by
      unfold axCoshHi axCoshLo
      ring
    rw [e]
    linarith

theorem lt_s2 : Tendsto (fun s : ℝ => s ^ 2) (𝓝[>] 0) (𝓝 0) :=
  bd_lim_eq (((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds) (by norm_num)

theorem lt_t_lim (c : ℝ) :
    Tendsto (fun s : ℝ => (ltAl c s - s ^ 2 * c ^ 2 / 4) / s ^ 4) (𝓝[>] 0) (𝓝 (-c ^ 4 / 48)) := by
  have L := (lt_s2.mul (lt_u_lim c)).const_add (-c ^ 4 / 48)
  refine bd_lim_eq (L.congr' ?_) (by ring)
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs0 : s ≠ 0 := ne_of_gt (Set.mem_Ioi.1 hs)
  field_simp
  ring

theorem lt_r_lim (c : ℝ) : Tendsto (fun s : ℝ => ltAl c s / s ^ 2) (𝓝[>] 0) (𝓝 (c ^ 2 / 4)) := by
  have L := (lt_s2.mul (lt_t_lim c)).const_add (c ^ 2 / 4)
  refine bd_lim_eq (L.congr' ?_) (by ring)
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs0 : s ≠ 0 := ne_of_gt (Set.mem_Ioi.1 hs)
  field_simp
  ring

theorem lt_tb_lim : Tendsto (fun s : ℝ => (ltBe s - s ^ 2 / 4) / s ^ 4) (𝓝[>] 0) (𝓝 (1 / 48)) := by
  have L := (lt_s2.mul lt_v_lim).const_add (1 / 48)
  refine bd_lim_eq (L.congr' ?_) (by ring)
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs0 : s ≠ 0 := ne_of_gt (Set.mem_Ioi.1 hs)
  field_simp
  ring

theorem lt_rb_lim : Tendsto (fun s : ℝ => ltBe s / s ^ 2) (𝓝[>] 0) (𝓝 (1 / 4)) := by
  have L := (lt_s2.mul lt_tb_lim).const_add (1 / 4)
  refine bd_lim_eq (L.congr' ?_) (by ring)
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs0 : s ≠ 0 := ne_of_gt (Set.mem_Ioi.1 hs)
  field_simp
  ring

theorem lt_lim4 {f : ℝ → ℝ → ℝ → ℝ → ℝ} (hf : Continuous (fun p : ℝ × ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2.1 p.2.2.2))
    {g0 g1 g2 g3 : ℝ → ℝ} {x0 x1 x2 x3 : ℝ} (h0 : Tendsto g0 (𝓝[>] 0) (𝓝 x0)) (h1 : Tendsto g1 (𝓝[>] 0) (𝓝 x1))
    (h2 : Tendsto g2 (𝓝[>] 0) (𝓝 x2)) (h3 : Tendsto g3 (𝓝[>] 0) (𝓝 x3)) :
    Tendsto (fun s => f (g0 s) (g1 s) (g2 s) (g3 s)) (𝓝[>] 0) (𝓝 (f x0 x1 x2 x3)) :=
  (hf.tendsto (x0, x1, x2, x3)).comp (h0.prodMk_nhds (h1.prodMk_nhds (h2.prodMk_nhds h3)))

theorem lt_lim5 {f : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ}
    (hf : Continuous (fun p : ℝ × ℝ × ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2))
    {g0 g1 g2 g3 g4 : ℝ → ℝ} {x0 x1 x2 x3 x4 : ℝ} (h0 : Tendsto g0 (𝓝[>] 0) (𝓝 x0)) (h1 : Tendsto g1 (𝓝[>] 0) (𝓝 x1))
    (h2 : Tendsto g2 (𝓝[>] 0) (𝓝 x2)) (h3 : Tendsto g3 (𝓝[>] 0) (𝓝 x3)) (h4 : Tendsto g4 (𝓝[>] 0) (𝓝 x4)) :
    Tendsto (fun s => f (g0 s) (g1 s) (g2 s) (g3 s) (g4 s)) (𝓝[>] 0) (𝓝 (f x0 x1 x2 x3 x4)) :=
  (hf.tendsto (x0, x1, x2, x3, x4)).comp (h0.prodMk_nhds (h1.prodMk_nhds (h2.prodMk_nhds (h3.prodMk_nhds h4))))

theorem lt_N4_cont : Continuous (fun p : ℝ × ℝ × ℝ × ℝ × ℝ => ltN4 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  unfold ltN4
  fun_prop

theorem lt_E_lim (n : Fin 3 → ℝ) (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) :
    Tendsto (fun s : ℝ => ltE s (n 0) (n 1) (n 2) (ltAl (n 0) s / s ^ 2) (ltAl (n 1) s / s ^ 2) (ltAl (n 2) s / s ^ 2) (ltBe s / s ^ 2) ((ltAl (n 0) s - s ^ 2 * n 0 ^ 2 / 4) / s ^ 4) ((ltAl (n 1) s - s ^ 2 * n 1 ^ 2 / 4) / s ^ 4) ((ltAl (n 2) s - s ^ 2 * n 2 ^ 2 / 4) / s ^ 4) ((ltBe s - s ^ 2 / 4) / s ^ 4) ((ltAl (n 0) s - s ^ 2 * n 0 ^ 2 / 4 + s ^ 4 * n 0 ^ 4 / 48) / s ^ 6) ((ltAl (n 1) s - s ^ 2 * n 1 ^ 2 / 4 + s ^ 4 * n 1 ^ 4 / 48) / s ^ 6) ((ltAl (n 2) s - s ^ 2 * n 2 ^ 2 / 4 + s ^ 4 * n 2 ^ 4 / 48) / s ^ 6) ((ltBe s - s ^ 2 / 4 - s ^ 4 / 48) / s ^ 6)) (𝓝[>] 0)
      (𝓝 (-3 / 5 * (1 - (n 0 ^ 6 + n 1 ^ 6 + n 2 ^ 6)))) := by
  have hs : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have P1 := ((((lt_u_lim (n 0)).add (lt_u_lim (n 1))).add (lt_u_lim (n 2))).sub lt_v_lim).const_mul 144
  have P2 := lt_lim4 (f := fun t0 t1 t2 tb => ltB (n 0) (n 1) (n 2) t0 t1 t2 tb) (by simp only [ltB]; fun_prop)
    (lt_t_lim (n 0)) (lt_t_lim (n 1)) (lt_t_lim (n 2)) lt_tb_lim
  have P3 := lt_s2.mul (lt_lim4 (f := ltN2) (by unfold ltN2; fun_prop)
    (lt_t_lim (n 0)) (lt_t_lim (n 1)) (lt_t_lim (n 2)) lt_tb_lim)
  have P4 := lt_lim4 (f := ltN3) (by unfold ltN3; fun_prop) (lt_r_lim (n 0)) (lt_r_lim (n 1)) (lt_r_lim (n 2)) lt_rb_lim
  have P5 := lt_s2.mul (lt_lim5 (f := ltN4) lt_N4_cont hs (lt_r_lim (n 0)) (lt_r_lim (n 1)) (lt_r_lim (n 2)) lt_rb_lim)
  have L := (((P1.add P2).add P3).add P4).add P5
  refine bd_lim_eq (L.congr' (Eventually.of_forall (fun s => ?_))) ?_
  · unfold ltE
    rfl
  · rw [← lt_val (n 0) (n 1) (n 2) hn]
    unfold ltE
    ring

theorem lt_RQ_lim (n : Fin 3 → ℝ) :
    Tendsto (fun s : ℝ => ltR (ltAl (n 0) s) (ltAl (n 1) s) (ltAl (n 2) s) (ltBe s) - 8 * Real.cos (s * n 0 / 2) * Real.cos (s * n 1 / 2) * Real.cos (s * n 2 / 2) * Real.cosh (s / 2)) (𝓝[>] 0) (𝓝 (-16)) := by
  have h : Continuous (fun s : ℝ => ltR (ltAl (n 0) s) (ltAl (n 1) s) (ltAl (n 2) s) (ltBe s) - 8 * Real.cos (s * n 0 / 2) * Real.cos (s * n 1 / 2) * Real.cos (s * n 2 / 2) * Real.cosh (s / 2)) := by
    unfold ltR ltAl ltBe
    fun_prop
  refine bd_lim_eq ((h.tendsto 0).mono_left nhdsWithin_le_nhds) ?_
  norm_num [ltR, ltAl, ltBe]

theorem lt_shell (n : Fin 3 → ℝ) (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) :
    Tendsto (fun s : ℝ => dispersion 0 (fun a => s * n a) (Real.cosh (s / 2)) / s ^ 6) (𝓝[>] 0)
      (𝓝 (-4 * (-3 / 5 * (1 - (n 0 ^ 6 + n 1 ^ 6 + n 2 ^ 6)) / -16))) := by
  have hRQ := lt_RQ_lim n
  have L := ((lt_E_lim n hn).div hRQ (by norm_num)).const_mul (-4)
  refine L.congr' ?_
  have hneg : ∀ᶠ s in 𝓝[>] (0 : ℝ), ltR (ltAl (n 0) s) (ltAl (n 1) s) (ltAl (n 2) s) (ltBe s) - 8 * Real.cos (s * n 0 / 2) * Real.cos (s * n 1 / 2) * Real.cos (s * n 2 / 2) * Real.cosh (s / 2) < 0 := hRQ.eventually (gt_mem_nhds (by norm_num))
  filter_upwards [self_mem_nhdsWithin, hneg] with s hs hlt
  have hs0 : s ≠ 0 := ne_of_gt (Set.mem_Ioi.1 hs)
  simp only [Pi.div_apply]
  have key := lt_alg s (n 0) (n 1) (n 2) (ltAl (n 0) s) (ltAl (n 1) s) (ltAl (n 2) s) (ltBe s)
    (ltAl (n 0) s / s ^ 2) (ltAl (n 1) s / s ^ 2) (ltAl (n 2) s / s ^ 2) (ltBe s / s ^ 2)
    ((ltAl (n 0) s - s ^ 2 * n 0 ^ 2 / 4) / s ^ 4) ((ltAl (n 1) s - s ^ 2 * n 1 ^ 2 / 4) / s ^ 4) ((ltAl (n 2) s - s ^ 2 * n 2 ^ 2 / 4) / s ^ 4) ((ltBe s - s ^ 2 / 4) / s ^ 4)
    ((ltAl (n 0) s - s ^ 2 * n 0 ^ 2 / 4 + s ^ 4 * n 0 ^ 4 / 48) / s ^ 6) ((ltAl (n 1) s - s ^ 2 * n 1 ^ 2 / 4 + s ^ 4 * n 1 ^ 4 / 48) / s ^ 6) ((ltAl (n 2) s - s ^ 2 * n 2 ^ 2 / 4 + s ^ 4 * n 2 ^ 4 / 48) / s ^ 6) ((ltBe s - s ^ 2 / 4 - s ^ 4 / 48) / s ^ 6) hn
    (by field_simp) (by field_simp) (by field_simp) (by field_simp)
    (by field_simp; ring) (by field_simp; ring) (by field_simp; ring) (by field_simp; ring)
    (by field_simp; ring) (by field_simp; ring) (by field_simp; ring) (by field_simp; ring)
  have hG : ltG (Real.cos (s * n 0 / 2)) (Real.cos (s * n 1 / 2)) (Real.cos (s * n 2 / 2)) (Real.cosh (s / 2)) * (ltR (ltAl (n 0) s) (ltAl (n 1) s) (ltAl (n 2) s) (ltBe s) - 8 * Real.cos (s * n 0 / 2) * Real.cos (s * n 1 / 2) * Real.cos (s * n 2 / 2) * Real.cosh (s / 2)) = ltN (ltAl (n 0) s) (ltAl (n 1) s) (ltAl (n 2) s) (ltBe s) :=
    lt_N_eq _ _ _ _
  rw [key] at hG
  have hD : dispersion 0 (fun a => s * n a) (Real.cosh (s / 2)) = -4 * ltG (Real.cos (s * n 0 / 2)) (Real.cos (s * n 1 / 2)) (Real.cos (s * n 2 / 2)) (Real.cosh (s / 2)) := lt_disp_cos _ _
  rw [hD]
  generalize ltG (Real.cos (s * n 0 / 2)) (Real.cos (s * n 1 / 2)) (Real.cos (s * n 2 / 2)) (Real.cosh (s / 2)) = gg at hG ⊢
  generalize ltR (ltAl (n 0) s) (ltAl (n 1) s) (ltAl (n 2) s) (ltBe s) - 8 * Real.cos (s * n 0 / 2) * Real.cos (s * n 1 / 2) * Real.cos (s * n 2 / 2) * Real.cosh (s / 2) = d at hG hlt ⊢
  generalize ltE s (n 0) (n 1) (n 2) (ltAl (n 0) s / s ^ 2) (ltAl (n 1) s / s ^ 2) (ltAl (n 2) s / s ^ 2) (ltBe s / s ^ 2) ((ltAl (n 0) s - s ^ 2 * n 0 ^ 2 / 4) / s ^ 4) ((ltAl (n 1) s - s ^ 2 * n 1 ^ 2 / 4) / s ^ 4) ((ltAl (n 2) s - s ^ 2 * n 2 ^ 2 / 4) / s ^ 4) ((ltBe s - s ^ 2 / 4) / s ^ 4) ((ltAl (n 0) s - s ^ 2 * n 0 ^ 2 / 4 + s ^ 4 * n 0 ^ 4 / 48) / s ^ 6) ((ltAl (n 1) s - s ^ 2 * n 1 ^ 2 / 4 + s ^ 4 * n 1 ^ 4 / 48) / s ^ 6) ((ltAl (n 2) s - s ^ 2 * n 2 ^ 2 / 4 + s ^ 4 * n 2 ^ 4 / 48) / s ^ 6) ((ltBe s - s ^ 2 / 4 - s ^ 4 / 48) / s ^ 6) = e at hG ⊢
  have hd : d ≠ 0 := hlt.ne
  have hg : gg = s ^ 6 * e / d := by
    rw [eq_div_iff hd]
    exact hG
  rw [hg]
  field_simp

def ltSc (y : ℝ) : ℝ := if y = 0 then 1 else y / Real.sinh y

theorem lt_sc_mul (y : ℝ) : y = Real.sinh y * ltSc y := by
  unfold ltSc
  split_ifs with h
  · simp [h]
  · have hs : Real.sinh y ≠ 0 := fun h0 => h (Real.sinh_eq_zero.1 h0)
    field_simp

theorem lt_sc_lim : Tendsto ltSc (𝓝 0) (𝓝 1) := by
  have hd := Real.hasDerivAt_sinh 0
  rw [hasDerivAt_iff_tendsto_slope, Real.cosh_zero] at hd
  have h2 := hd.inv₀ one_ne_zero
  rw [inv_one] at h2
  have h3 : Tendsto ltSc (𝓝[≠] 0) (𝓝 1) := by
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy0 : y ≠ 0 := hy
    simp [ltSc, hy0, slope_def_field, Real.sinh_zero]
  have h4 : Tendsto ltSc (pure 0) (𝓝 1) := by
    have := tendsto_pure_nhds ltSc 0
    rwa [show ltSc 0 = 1 by simp [ltSc]] at this
  rw [← nhdsNE_sup_pure (0 : ℝ)]
  exact h3.sup h4

theorem lt_cosh_sub (x y : ℝ) :
    Real.cosh x - Real.cosh y = 2 * Real.sinh ((x + y) / 2) * Real.sinh ((x - y) / 2) := by
  obtain ⟨a, b, rfl, rfl⟩ : ∃ a b : ℝ, x = a + b ∧ y = a - b := ⟨(x + y) / 2, (x - y) / 2, by ring, by ring⟩
  rw [show (a + b + (a - b)) / 2 = a by ring, show (a + b - (a - b)) / 2 = b by ring, Real.cosh_add, Real.cosh_sub]
  ring

theorem lt_qa (n : Fin 3 → ℝ) : Tendsto (fun s : ℝ => qa 0 (fun a => s * n a)) (𝓝[>] 0) (𝓝 (-20)) := by
  have h : Continuous (fun s : ℝ => qa 0 (fun a => s * n a)) := by
    simp only [qa, cosSum, A0, A1, A2]
    fun_prop
  refine bd_lim_eq ((h.tendsto 0).mono_left nhdsWithin_le_nhds) ?_
  show qa 0 (fun a => 0 * n a) = _
  rw [bd_zero, qa_axis_zero]
  norm_num

theorem lt_qb (n : Fin 3 → ℝ) : Tendsto (fun s : ℝ => qb 0 (fun a => s * n a)) (𝓝[>] 0) (𝓝 (-32)) := by
  have h : Continuous (fun s : ℝ => qb 0 (fun a => s * n a)) := by
    simp only [qb, cosSum, cosProd, A0, A1, A2]
    fun_prop
  refine bd_lim_eq ((h.tendsto 0).mono_left nhdsWithin_le_nhds) ?_
  show qb 0 (fun a => 0 * n a) = _
  rw [bd_zero, qb_axis_zero]
  norm_num

theorem lt_qc (n : Fin 3 → ℝ) : Tendsto (fun s : ℝ => qc 0 (fun a => s * n a)) (𝓝[>] 0) (𝓝 52) := by
  have h : Continuous (fun s : ℝ => qc 0 (fun a => s * n a)) := by
    simp only [qc, cosSum, cosProd]
    fun_prop
  refine bd_lim_eq ((h.tendsto 0).mono_left nhdsWithin_le_nhds) ?_
  show qc 0 (fun a => 0 * n a) = _
  rw [bd_zero, qc_axis_zero]
  norm_num

theorem lt_upper (n : Fin 3 → ℝ) : Tendsto (fun s : ℝ => upperRoot 0 (fun a => s * n a)) (𝓝[>] 0) (𝓝 1) := by
  have L := ((lt_qb n).neg.sub ((((lt_qb n).pow 2).sub (((lt_qa n).const_mul 4).mul (lt_qc n))).sqrt)).div
    ((lt_qa n).const_mul 2) (by norm_num)
  unfold upperRoot
  refine bd_lim_eq L ?_
  have h72 : Real.sqrt 5184 = 72 := by
    rw [show (5184 : ℝ) = 72 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  norm_num [h72]

theorem lt_general (n : Fin 3 → ℝ) (c : ℝ)
    (hD : Tendsto (fun s : ℝ => dispersion 0 (fun a => s * n a) (Real.cosh (s / 2)) / s ^ 6) (𝓝[>] 0) (𝓝 c)) :
    Tendsto (fun s : ℝ => (s ^ 2 - (2 * waveRate 0 (fun a => s * n a)) ^ 2) / s ^ 6) (𝓝[>] 0) (𝓝 (-c / 9)) := by
  have hu := lt_upper n
  have hsq : Tendsto (fun s : ℝ => (2 * waveRate 0 (fun a => s * n a) / 2) ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have hup : Tendsto (fun s : ℝ => 2 * (upperRoot 0 (fun a => s * n a) - 1)) (𝓝[>] 0) (𝓝 0) :=
      bd_lim_eq ((hu.sub_const 1).const_mul 2) (by norm_num)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
      (Eventually.of_forall (fun s => sq_nonneg _)) (Eventually.of_forall (fun s => ?_))
    show (2 * waveRate 0 (fun a => s * n a) / 2) ^ 2 ≤ 2 * (upperRoot 0 (fun a => s * n a) - 1)
    have hc := axCosh_lower (2 * waveRate 0 (fun a => s * n a) / 2)
    rw [← upper_eq_cosh_k] at hc
    unfold axCoshLo at hc
    have hy := sq_nonneg (2 * waveRate 0 (fun a => s * n a) / 2)
    nlinarith [pow_nonneg hy 2, pow_nonneg hy 3, pow_nonneg hy 4]
  have hE2 : Tendsto (fun s : ℝ => 2 * waveRate 0 (fun a => s * n a) / 2) (𝓝[>] 0) (𝓝 0) := by
    have h := hsq.sqrt
    rw [Real.sqrt_zero] at h
    refine h.congr (fun s => ?_)
    have hE := light_E_nonneg (fun a => s * n a)
    exact Real.sqrt_sq (by linarith)
  have hs2 : Tendsto (fun s : ℝ => s / 2) (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous (fun s : ℝ => s / 2) := by fun_prop
    exact bd_lim_eq ((h.tendsto 0).mono_left nhdsWithin_le_nhds) (by norm_num)
  have hp : Tendsto (fun s : ℝ => ((2 * waveRate 0 (fun a => s * n a) / 2 + s / 2) / 2)) (𝓝[>] 0) (𝓝 0) :=
    bd_lim_eq ((hE2.add hs2).div_const 2) (by norm_num)
  have hq : Tendsto (fun s : ℝ => ((2 * waveRate 0 (fun a => s * n a) / 2 - s / 2) / 2)) (𝓝[>] 0) (𝓝 0) :=
    bd_lim_eq ((hE2.sub hs2).div_const 2) (by norm_num)
  have hGp := lt_sc_lim.comp hp
  have hGq := lt_sc_lim.comp hq
  have hC : Tendsto (fun s : ℝ => Real.cosh (s / 2)) (𝓝[>] 0) (𝓝 1) := by
    have h : Continuous (fun s : ℝ => Real.cosh (s / 2)) := by fun_prop
    refine bd_lim_eq ((h.tendsto 0).mono_left nhdsWithin_le_nhds) ?_
    simp
  have hden : Tendsto (fun s : ℝ => -(qa 0 (fun a => s * n a) * (Real.cosh (s / 2) + upperRoot 0 (fun a => s * n a)) +
      qb 0 (fun a => s * n a))) (𝓝[>] 0) (𝓝 72) := by
    refine bd_lim_eq (((lt_qa n).mul (hC.add hu)).add (lt_qb n)).neg ?_
    norm_num
  have hlim := (((hD.div hden (by norm_num)).mul hGp).mul hGq).const_mul (-8)
  refine bd_lim_eq (hlim.congr' ?_) (by ring)
  have hpos := hden.eventually (lt_mem_nhds (show (0 : ℝ) < 72 by norm_num))
  filter_upwards [self_mem_nhdsWithin, hpos] with s hs hd
  have hs0 : s ≠ 0 := ne_of_gt (Set.mem_Ioi.1 hs)
  simp only [Function.comp_apply, Pi.div_apply]
  have hfac := disp_factor_upper 0 (by norm_num) (fun a => s * n a) (Real.cosh (s / 2))
  have hcc := lt_cosh_sub (2 * waveRate 0 (fun a => s * n a) / 2) (s / 2)
  rw [← upper_eq_cosh_k] at hcc
  have hsp := lt_sc_mul ((2 * waveRate 0 (fun a => s * n a) / 2 + s / 2) / 2)
  have hsq' := lt_sc_mul ((2 * waveRate 0 (fun a => s * n a) / 2 - s / 2) / 2)
  have key : s ^ 2 - (2 * waveRate 0 (fun a => s * n a)) ^ 2 =
      -8 * (upperRoot 0 (fun a => s * n a) - Real.cosh (s / 2)) * ltSc ((2 * waveRate 0 (fun a => s * n a) / 2 + s / 2) / 2) * ltSc ((2 * waveRate 0 (fun a => s * n a) / 2 - s / 2) / 2) := by
    rw [hcc]
    linear_combination (-16 * ((2 * waveRate 0 (fun a => s * n a) / 2 - s / 2) / 2)) * hsp + (-16 * Real.sinh ((2 * waveRate 0 (fun a => s * n a) / 2 + s / 2) / 2) * ltSc ((2 * waveRate 0 (fun a => s * n a) / 2 + s / 2) / 2)) * hsq'
  rw [key, hfac]
  generalize ltSc ((2 * waveRate 0 (fun a => s * n a) / 2 + s / 2) / 2) = gp
  generalize ltSc ((2 * waveRate 0 (fun a => s * n a) / 2 - s / 2) / 2) = gq
  generalize qa 0 (fun a => s * n a) * (Real.cosh (s / 2) + upperRoot 0 (fun a => s * n a)) + qb 0 (fun a => s * n a) = X at hd ⊢
  have hX : X ≠ 0 := by intro h; rw [h] at hd; norm_num at hd
  field_simp
  ring

theorem light_dir (n : Fin 3 → ℝ) (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) :
    Tendsto (fun s : ℝ => (s ^ 2 - (2 * waveRate 0 (fun a => s * n a)) ^ 2) / s ^ 6) (𝓝[>] 0)
      (𝓝 ((1 - (n 0 ^ 6 + n 1 ^ 6 + n 2 ^ 6)) / 60)) := by
  refine bd_lim_eq (lt_general n _ (lt_shell n hn)) ?_
  ring

theorem lt_pairs (n : Fin 3 → ℝ) (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) :
    (1 - (n 0 ^ 6 + n 1 ^ 6 + n 2 ^ 6)) / 60 = (n 0 ^ 2 + n 1 ^ 2) * (n 1 ^ 2 + n 2 ^ 2) * (n 0 ^ 2 + n 2 ^ 2) / 20 := by
  linear_combination (-((n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2) ^ 2 + (n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2) + 1) / 60) * hn

theorem light_dir_slower (n : Fin 3 → ℝ) (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1)
    (h6 : n 0 ^ 6 + n 1 ^ 6 + n 2 ^ 6 < 1) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), 2 * waveRate 0 (fun a => s * n a) < s := by
  have hpos : (0 : ℝ) < (1 - (n 0 ^ 6 + n 1 ^ 6 + n 2 ^ 6)) / 60 := by linarith
  have hev := (light_dir n hn).eventually (lt_mem_nhds hpos)
  filter_upwards [hev, self_mem_nhdsWithin] with s h hs
  have hs0 : 0 < s := hs
  have hs6 : 0 < s ^ 6 := by positivity
  have hE := light_E_nonneg (fun a => s * n a)
  have h2 : 0 < s ^ 2 - (2 * waveRate 0 (fun a => s * n a)) ^ 2 := by
    have := (lt_div_iff₀ hs6).1 h
    linarith
  nlinarith

end

end RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum
