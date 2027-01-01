import Mathlib
import RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum.DiagOrder

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum

open Filter Topology Finset

noncomputable section

def fcShell (c w : ℝ) : ℝ :=
  4 * (8 * c ^ 4 - 12 * c ^ 2 + 9) * w ^ 2 + 32 * c ^ 2 * w - 4 * (6 * c ^ 4 - 18 * c ^ 2 + 25)

theorem face_dispersion (s w : ℝ) : dispersion 0 ![s, s, 0] w = -fcShell (Real.cos (s / 2)) w := by
  have hs := Real.sin_sq_add_cos_sq (s / 2)
  have h2 : Real.sin s = 2 * Real.sin (s / 2) * Real.cos (s / 2) := by
    rw [← Real.sin_two_mul]
    ring_nf
  have h3 : Real.cos s = 2 * Real.cos (s / 2) ^ 2 - 1 := by
    rw [← Real.cos_two_mul]
    ring_nf
  simp only [dispersion, cosProd, cosSum, A0, A1, A2, fcShell, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, zero_div, Real.cos_zero, Real.sin_zero, mul_one, mul_zero, zero_mul, add_zero]
  rw [h2, h3]
  linear_combination (8 * Real.cos (s / 2) ^ 2 * (2 * w + 1) ^ 2) * hs

def fcWLo (y : ℝ) : ℝ := axCoshLo (2 * y)
def fcWHi (y : ℝ) : ℝ := axCoshHi (2 * y)

def fcTlo (y : ℝ) : ℝ := (288/5) + (20/7) * y ^ 1 + (-6721/1575) * y ^ 2 + (97213/302400) * y ^ 3 + (1933/25200) * y ^ 4 + (-30294097/3048192000) * y ^ 5 + (35983/338688000) * y ^ 6 + (27177313/1646023680000) * y ^ 7 + (785639/823011840000) * y ^ 8 + (-100487/27653197824000) * y ^ 9 + (-11089339/518497459200000) * y ^ 10 + (24632521/11061279129600000) * y ^ 11 + (-209873521/1493272682496000000) * y ^ 12 + (400511623/44599077450547200000) * y ^ 13 + (-1541671/2477726525030400000) * y ^ 14 + (252150343/6689861617582080000000) * y ^ 15 + (-12071873/6689861617582080000000) * y ^ 16 + (10269178567/151726061486761574400000000) * y ^ 17 + (-38161307/18965757685845196800000000) * y ^ 18 + (7943/165881262558412800000000) * y ^ 19 + (-195061/213364773965758464000000000) * y ^ 20 + (132829/9558741873665979187200000000) * y ^ 21 + (-23623/143381128104989687808000000000) * y ^ 22 + (3139/2150716921574845317120000000000) * y ^ 23 + (-19/2150716921574845317120000000000) * y ^ 24 + (1/34411470745197525073920000000000) * y ^ 25

def fcThi (y : ℝ) : ℝ := (288/5) + (20/7) * y ^ 1 + (-67199/15750) * y ^ 2 + (11926/37125) * y ^ 3 + (1542553/19958400) * y ^ 4 + (-1626793811/167650560000) * y ^ 5 + (-39141607/502951680000) * y ^ 6 + (2532497861/45265651200000) * y ^ 7 + (-899675471/387991296000000) * y ^ 8 + (-166263940361/5019055405056000000) * y ^ 9 + (92779243681/12547638512640000000) * y ^ 10 + (-14474393281/25095277025280000000) * y ^ 11 + (31540588567/1003811081011200000000) * y ^ 12 + (-4007149587389/6071049417955737600000000) * y ^ 13 + (-13179203633/260187832198103040000000) * y ^ 14 + (2361539976937/375646182736011264000000000) * y ^ 15 + (-184959696193/445210290650087424000000000) * y ^ 16 + (19454422129507/917942671994907525120000000000) * y ^ 17 + (-27054537167681/30292108175831948328960000000000) * y ^ 18 + (237940350889/7573027043957987082240000000000) * y ^ 19 + (-10093841568043/10905158943299501398425600000000000) * y ^ 20 + (924842092730477/40305467454434957168581017600000000000) * y ^ 21 + (-12120567931559/25190917159021848230363136000000000000) * y ^ 22 + (64724996477/7557275147706554469108940800000000000) * y ^ 23 + (-7342257443/56679563607799158518317056000000000000) * y ^ 24 + (2823227591/1700386908233974755549511680000000000000) * y ^ 25 + (-584278589/32647428638092315306550624256000000000000) * y ^ 26 + (2719291/17003869082339747555495116800000000000000) * y ^ 27 + (-628729/544123810634871921775843737600000000000000) * y ^ 28 + (379229/58765371548566167551791123660800000000000000) * y ^ 29 + (-409/16026919513245318423215760998400000000000000) * y ^ 30 + (1/17483912196267620098053557452800000000000000) * y ^ 31

theorem fc_poly_lo (y : ℝ) : fcShell (axCosLo y) (fcWLo y) = y ^ 3 * fcTlo y := by
  unfold fcShell axCosLo fcWLo axCoshLo fcTlo
  ring

theorem fc_poly_hi (y : ℝ) : fcShell (axCosHi y) (fcWHi y) = y ^ 3 * fcThi y := by
  unfold fcShell axCosHi axCosLo fcWHi axCoshHi axCoshLo fcThi
  ring

theorem fcTlo_pos (y : ℝ) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) : 0 < fcTlo y := by
  have p1 := pow_le_one₀ (n := 1) hy0 hy1
  have q1 : 0 ≤ y ^ 1 := pow_nonneg hy0 1
  have p2 := pow_le_one₀ (n := 2) hy0 hy1
  have q2 : 0 ≤ y ^ 2 := pow_nonneg hy0 2
  have p3 := pow_le_one₀ (n := 3) hy0 hy1
  have q3 : 0 ≤ y ^ 3 := pow_nonneg hy0 3
  have p4 := pow_le_one₀ (n := 4) hy0 hy1
  have q4 : 0 ≤ y ^ 4 := pow_nonneg hy0 4
  have p5 := pow_le_one₀ (n := 5) hy0 hy1
  have q5 : 0 ≤ y ^ 5 := pow_nonneg hy0 5
  have p6 := pow_le_one₀ (n := 6) hy0 hy1
  have q6 : 0 ≤ y ^ 6 := pow_nonneg hy0 6
  have p7 := pow_le_one₀ (n := 7) hy0 hy1
  have q7 : 0 ≤ y ^ 7 := pow_nonneg hy0 7
  have p8 := pow_le_one₀ (n := 8) hy0 hy1
  have q8 : 0 ≤ y ^ 8 := pow_nonneg hy0 8
  have p9 := pow_le_one₀ (n := 9) hy0 hy1
  have q9 : 0 ≤ y ^ 9 := pow_nonneg hy0 9
  have p10 := pow_le_one₀ (n := 10) hy0 hy1
  have q10 : 0 ≤ y ^ 10 := pow_nonneg hy0 10
  have p11 := pow_le_one₀ (n := 11) hy0 hy1
  have q11 : 0 ≤ y ^ 11 := pow_nonneg hy0 11
  have p12 := pow_le_one₀ (n := 12) hy0 hy1
  have q12 : 0 ≤ y ^ 12 := pow_nonneg hy0 12
  have p13 := pow_le_one₀ (n := 13) hy0 hy1
  have q13 : 0 ≤ y ^ 13 := pow_nonneg hy0 13
  have p14 := pow_le_one₀ (n := 14) hy0 hy1
  have q14 : 0 ≤ y ^ 14 := pow_nonneg hy0 14
  have p15 := pow_le_one₀ (n := 15) hy0 hy1
  have q15 : 0 ≤ y ^ 15 := pow_nonneg hy0 15
  have p16 := pow_le_one₀ (n := 16) hy0 hy1
  have q16 : 0 ≤ y ^ 16 := pow_nonneg hy0 16
  have p17 := pow_le_one₀ (n := 17) hy0 hy1
  have q17 : 0 ≤ y ^ 17 := pow_nonneg hy0 17
  have p18 := pow_le_one₀ (n := 18) hy0 hy1
  have q18 : 0 ≤ y ^ 18 := pow_nonneg hy0 18
  have p19 := pow_le_one₀ (n := 19) hy0 hy1
  have q19 : 0 ≤ y ^ 19 := pow_nonneg hy0 19
  have p20 := pow_le_one₀ (n := 20) hy0 hy1
  have q20 : 0 ≤ y ^ 20 := pow_nonneg hy0 20
  have p21 := pow_le_one₀ (n := 21) hy0 hy1
  have q21 : 0 ≤ y ^ 21 := pow_nonneg hy0 21
  have p22 := pow_le_one₀ (n := 22) hy0 hy1
  have q22 : 0 ≤ y ^ 22 := pow_nonneg hy0 22
  have p23 := pow_le_one₀ (n := 23) hy0 hy1
  have q23 : 0 ≤ y ^ 23 := pow_nonneg hy0 23
  have p24 := pow_le_one₀ (n := 24) hy0 hy1
  have q24 : 0 ≤ y ^ 24 := pow_nonneg hy0 24
  have p25 := pow_le_one₀ (n := 25) hy0 hy1
  have q25 : 0 ≤ y ^ 25 := pow_nonneg hy0 25
  unfold fcTlo
  linarith

theorem fc_mono_w (c w w' : ℝ) (hw : 0 ≤ w) (hww : w ≤ w') : fcShell c w ≤ fcShell c w' := by
  unfold fcShell
  have ha : 0 ≤ 4 * (8 * c ^ 4 - 12 * c ^ 2 + 9) := by nlinarith [sq_nonneg (4 * c ^ 2 - 3)]
  have hb : 0 ≤ 32 * c ^ 2 := by positivity
  have h1 : w ^ 2 ≤ w' ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left hww hb]

theorem fc_mono_c (c c' w : ℝ) (hc : 0.95 ≤ c) (hcc : c ≤ c') (hc1 : c' ≤ 1) (hw : 0 ≤ w) :
    fcShell c w ≤ fcShell c' w := by
  unfold fcShell
  set v := c ^ 2 with hvdef
  set v' := c' ^ 2 with hv'def
  have hv : 0.9025 ≤ v := by rw [hvdef]; nlinarith
  have hvv : v ≤ v' := by rw [hvdef, hv'def]; nlinarith
  have hv1 : v' ≤ 1 := by rw [hv'def]; nlinarith
  have e4 : ∀ z : ℝ, z ^ 4 = (z ^ 2) ^ 2 := by intro z; ring
  rw [e4 c, e4 c', ← hvdef, ← hv'def]
  have hA : 8 * v ^ 2 - 12 * v + 9 ≤ 8 * v' ^ 2 - 12 * v' + 9 := by nlinarith
  have hD : 6 * v' ^ 2 - 18 * v' + 25 ≤ 6 * v ^ 2 - 18 * v + 25 := by nlinarith
  have hw2 : 0 ≤ w ^ 2 := sq_nonneg w
  nlinarith [mul_le_mul_of_nonneg_right hA hw2, mul_le_mul_of_nonneg_right hvv hw]

theorem fc_sqrt2_le : Real.sqrt 2 ≤ 2 := by
  rw [Real.sqrt_le_left (by norm_num)]
  norm_num

theorem face_shell_bounds (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 0.3) :
    x ^ 6 * fcTlo (x ^ 2) ≤ fcShell (Real.cos x) (Real.cosh (Real.sqrt 2 * x)) ∧
      fcShell (Real.cos x) (Real.cosh (Real.sqrt 2 * x)) ≤ x ^ 6 * fcThi (x ^ 2) := by
  have hy0 : 0 ≤ x ^ 2 := sq_nonneg x
  have hy1 : x ^ 2 ≤ 1 := by nlinarith
  have hy9 : x ^ 2 ≤ 0.09 := by nlinarith
  have e3 : (Real.sqrt 2 * x) ^ 2 = 2 * x ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hs3 : 0 ≤ Real.sqrt 2 * x := mul_nonneg (Real.sqrt_nonneg 2) hx0
  have hs31 : |Real.sqrt 2 * x| ≤ 1 := by
    rw [abs_of_nonneg hs3]
    nlinarith [fc_sqrt2_le, Real.sqrt_nonneg 2]
  have hWlo : fcWLo (x ^ 2) ≤ Real.cosh (Real.sqrt 2 * x) := by
    have := axCosh_lower (Real.sqrt 2 * x)
    rw [e3] at this
    exact this
  have hWhi : Real.cosh (Real.sqrt 2 * x) ≤ fcWHi (x ^ 2) := by
    have := axCosh_upper (Real.sqrt 2 * x) hs31
    rw [e3] at this
    exact this
  have hclo := axCos_lower x hy1
  have hchi := axCos_upper x hy1
  have hcLo95 : 0.95 ≤ axCosLo (x ^ 2) := by
    unfold axCosLo
    have g2 := pow_nonneg hy0 2
    have g4 := pow_nonneg hy0 4
    have p3 : (x ^ 2) ^ 3 ≤ 1 := pow_le_one₀ hy0 hy1
    have p5 : (x ^ 2) ^ 5 ≤ 1 := pow_le_one₀ hy0 hy1
    nlinarith
  have hcHi1 : axCosHi (x ^ 2) ≤ 1 := by
    unfold axCosHi axCosLo
    have g3 := pow_nonneg hy0 3
    have g5 := pow_nonneg hy0 5
    have p2 : (x ^ 2) ^ 2 ≤ x ^ 2 := by nlinarith
    have p4 : (x ^ 2) ^ 4 ≤ x ^ 2 := by
      have := pow_le_one₀ (n := 3) hy0 hy1
      nlinarith
    have p6 : (x ^ 2) ^ 6 ≤ x ^ 2 := by
      have := pow_le_one₀ (n := 5) hy0 hy1
      nlinarith
    nlinarith
  have hW0 : 0 ≤ fcWLo (x ^ 2) := by
    unfold fcWLo axCoshLo
    positivity
  constructor
  · have h1 := fc_mono_c (axCosLo (x ^ 2)) (Real.cos x) (Real.cosh (Real.sqrt 2 * x)) hcLo95 hclo
      (le_trans hchi hcHi1) (le_trans hW0 hWlo)
    have h2 := fc_mono_w (axCosLo (x ^ 2)) (fcWLo (x ^ 2)) (Real.cosh (Real.sqrt 2 * x)) hW0 hWlo
    rw [fc_poly_lo] at h2
    have e : (x ^ 2) ^ 3 = x ^ 6 := by ring
    rw [e] at h2
    linarith
  · have h1 := fc_mono_c (Real.cos x) (axCosHi (x ^ 2)) (Real.cosh (Real.sqrt 2 * x)) (le_trans hcLo95 hclo) hchi hcHi1
      (le_trans hW0 hWlo)
    have h2 := fc_mono_w (axCosHi (x ^ 2)) (Real.cosh (Real.sqrt 2 * x)) (fcWHi (x ^ 2)) (le_trans hW0 hWlo) hWhi
    rw [fc_poly_hi] at h2
    have e : (x ^ 2) ^ 3 = x ^ 6 := by ring
    rw [e] at h2
    linarith

theorem face_slower (s : ℝ) (h0 : 0 < s) (h1 : s ≤ 3 / 5) : 2 * waveRate 0 ![s, s, 0] < Real.sqrt 2 * s := by
  have hpos : 0 ≤ Real.sqrt 2 * s := mul_nonneg (Real.sqrt_nonneg 2) h0.le
  rw [slower_iff 0 (by norm_num) _ _ hpos, face_dispersion]
  have e : Real.sqrt 2 * s / 2 = Real.sqrt 2 * (s / 2) := by ring
  rw [e]
  obtain ⟨hlo, -⟩ := face_shell_bounds (s / 2) (by linarith) (by linarith)
  have hT := fcTlo_pos ((s / 2) ^ 2) (sq_nonneg _) (by nlinarith)
  have h6 : 0 < (s / 2) ^ 6 := by positivity
  have := mul_pos h6 hT
  linarith

theorem qa_face_cont : Continuous (fun s : ℝ => qa 0 ![s, s, 0]) := by
  unfold qa cosSum A0 A1 A2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
  fun_prop

theorem qb_face_cont : Continuous (fun s : ℝ => qb 0 ![s, s, 0]) := by
  unfold qb cosSum cosProd A0 A1 A2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
  fun_prop

theorem face_order :
    Tendsto (fun s : ℝ => (2 * s ^ 2 - (2 * waveRate 0 ![s, s, 0]) ^ 2) / s ^ 6) (𝓝[>] 0) (𝓝 (1 / 10)) := by
  have hlt : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s ∧ s ≤ 3 / 5 := by
    have : Set.Ioc (0 : ℝ) (3 / 5) ∈ 𝓝[>] (0 : ℝ) := Ioc_mem_nhdsGT (by norm_num)
    filter_upwards [this] with s hs
    exact hs
  have hs0 : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hEt : Tendsto (fun s : ℝ => 2 * waveRate 0 ![s, s, 0]) (𝓝[>] 0) (𝓝 0) := by
    have h3 : Tendsto (fun s : ℝ => Real.sqrt 2 * s) (𝓝[>] 0) (𝓝 0) := by simpa using hs0.const_mul (Real.sqrt 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3 (Eventually.of_forall (fun s => light_E_nonneg _)) ?_
    filter_upwards [hlt] with s hs
    exact (face_slower s hs.1 hs.2).le
  have hE2 : Tendsto (fun s : ℝ => 2 * waveRate 0 ![s, s, 0] / 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using hEt.div_const 2
  have hu : Tendsto (fun s : ℝ => upperRoot 0 ![s, s, 0]) (𝓝[>] 0) (𝓝 1) := by
    have h := (Real.continuous_cosh.tendsto 0).comp hE2
    rw [Real.cosh_zero] at h
    refine h.congr (fun s => ?_)
    exact (upper_eq_cosh_k _).symm
  have hC : Tendsto (fun s : ℝ => Real.cosh (Real.sqrt 2 * (s / 2))) (𝓝[>] 0) (𝓝 1) := by
    have h : Continuous (fun s : ℝ => Real.cosh (Real.sqrt 2 * (s / 2))) := by fun_prop
    have := tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ)) (h.tendsto 0)
    simpa using this
  have hqa : Tendsto (fun s : ℝ => qa 0 ![s, s, 0]) (𝓝[>] 0) (𝓝 (-20)) := by
    have := tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ)) (qa_face_cont.tendsto 0)
    rwa [qa_diag_zero] at this
  have hqb : Tendsto (fun s : ℝ => qb 0 ![s, s, 0]) (𝓝[>] 0) (𝓝 (-32)) := by
    have := tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ)) (qb_face_cont.tendsto 0)
    rwa [qb_diag_zero] at this
  have hnD : Tendsto (fun s : ℝ => -(qa 0 ![s, s, 0] * (Real.cosh (Real.sqrt 2 * (s / 2)) + upperRoot 0 ![s, s, 0]) +
      qb 0 ![s, s, 0])) (𝓝[>] 0) (𝓝 72) := by
    have := ((hqa.mul (hC.add hu)).add hqb).neg
    have e : -(-20 * (1 + 1) + -32 : ℝ) = 72 := by norm_num
    rw [e] at this
    exact this
  have hy : Tendsto (fun s : ℝ => (s / 2) ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous (fun s : ℝ => (s / 2) ^ 2) := by fun_prop
    have := tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ)) (h.tendsto 0)
    simpa using this
  have hTlo : Tendsto (fun s : ℝ => fcTlo ((s / 2) ^ 2)) (𝓝[>] 0) (𝓝 (288 / 5)) := by
    have hcont : Continuous fcTlo := by unfold fcTlo; fun_prop
    have := (hcont.tendsto 0).comp hy
    have e : fcTlo 0 = 288 / 5 := by unfold fcTlo; norm_num
    rw [e] at this
    exact this
  have hThi : Tendsto (fun s : ℝ => fcThi ((s / 2) ^ 2)) (𝓝[>] 0) (𝓝 (288 / 5)) := by
    have hcont : Continuous fcThi := by unfold fcThi; fun_prop
    have := (hcont.tendsto 0).comp hy
    have e : fcThi 0 = 288 / 5 := by unfold fcThi; norm_num
    rw [e] at this
    exact this
  have hF : Tendsto (fun s : ℝ => fcShell (Real.cos (s / 2)) (Real.cosh (Real.sqrt 2 * (s / 2))) / (s / 2) ^ 6) (𝓝[>] 0)
      (𝓝 (288 / 5)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hTlo hThi ?_ ?_
    · filter_upwards [hlt] with s hs
      have h6 : 0 < (s / 2) ^ 6 := by have := hs.1; positivity
      rw [le_div_iff₀ h6]
      have := (face_shell_bounds (s / 2) (by linarith [hs.1]) (by linarith [hs.2])).1
      linarith
    · filter_upwards [hlt] with s hs
      have h6 : 0 < (s / 2) ^ 6 := by have := hs.1; positivity
      rw [div_le_iff₀ h6]
      have := (face_shell_bounds (s / 2) (by linarith [hs.1]) (by linarith [hs.2])).2
      linarith
  have hp : Tendsto (fun s : ℝ => (Real.sqrt 2 * s + 2 * waveRate 0 ![s, s, 0]) / 4) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := ((hs0.const_mul (Real.sqrt 2)).add hEt).div_const 4
      simpa using this
    · filter_upwards [hlt] with s hs
      have := light_E_nonneg ![s, s, 0]
      have h3 : 0 < Real.sqrt 2 * s := mul_pos (by positivity) hs.1
      show 0 < (Real.sqrt 2 * s + 2 * waveRate 0 ![s, s, 0]) / 4
      linarith
  have hq : Tendsto (fun s : ℝ => (Real.sqrt 2 * s - 2 * waveRate 0 ![s, s, 0]) / 4) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := ((hs0.const_mul (Real.sqrt 2)).sub hEt).div_const 4
      simpa using this
    · filter_upwards [hlt] with s hs
      have := face_slower s hs.1 hs.2
      show 0 < (Real.sqrt 2 * s - 2 * waveRate 0 ![s, s, 0]) / 4
      linarith
  have hrp := axSinh_ratio.comp hp
  have hrq := axSinh_ratio.comp hq
  have hlim := ((((hF.div hnD (by norm_num)).mul hrp).mul hrq).const_mul (8 / 64))
  have ev : (8 / 64 : ℝ) * (288 / 5 / 72 * 1 * 1) = 1 / 10 := by norm_num
  rw [ev] at hlim
  refine hlim.congr' ?_
  filter_upwards [hlt] with s hs
  have hEs := face_slower s hs.1 hs.2
  have hEn := light_E_nonneg ![s, s, 0]
  have h3 : 0 < Real.sqrt 2 * s := mul_pos (by positivity) hs.1
  have hpp : 0 < (Real.sqrt 2 * s + 2 * waveRate 0 ![s, s, 0]) / 4 := by linarith
  have hqq : 0 < (Real.sqrt 2 * s - 2 * waveRate 0 ![s, s, 0]) / 4 := by linarith
  have hsp : Real.sinh ((Real.sqrt 2 * s + 2 * waveRate 0 ![s, s, 0]) / 4) ≠ 0 := (Real.sinh_pos_iff.2 hpp).ne'
  have hsq : Real.sinh ((Real.sqrt 2 * s - 2 * waveRate 0 ![s, s, 0]) / 4) ≠ 0 := (Real.sinh_pos_iff.2 hqq).ne'

  have hd := face_dispersion s (Real.cosh (Real.sqrt 2 * (s / 2)))
  have hf := disp_factor_upper 0 (by norm_num) ![s, s, 0] (Real.cosh (Real.sqrt 2 * (s / 2)))
  have hshell : fcShell (Real.cos (s / 2)) (Real.cosh (Real.sqrt 2 * (s / 2))) =
      (Real.cosh (Real.sqrt 2 * (s / 2)) - upperRoot 0 ![s, s, 0]) *
        -(qa 0 ![s, s, 0] * (Real.cosh (Real.sqrt 2 * (s / 2)) + upperRoot 0 ![s, s, 0]) + qb 0 ![s, s, 0]) := by
    linear_combination hd - hf

  have hnD0 : -(qa 0 ![s, s, 0] * (Real.cosh (Real.sqrt 2 * (s / 2)) + upperRoot 0 ![s, s, 0]) + qb 0 ![s, s, 0]) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hshell
    obtain ⟨hlo, -⟩ := face_shell_bounds (s / 2) (by linarith [hs.1]) (by linarith [hs.2])
    have hT := fcTlo_pos ((s / 2) ^ 2) (sq_nonneg _) (by nlinarith [hs.1, hs.2])
    have h6 : 0 < (s / 2) ^ 6 := by have := hs.1; positivity
    have := mul_pos h6 hT
    linarith
  have hcc : Real.cosh (Real.sqrt 2 * (s / 2)) - upperRoot 0 ![s, s, 0] =
      2 * Real.sinh ((Real.sqrt 2 * s + 2 * waveRate 0 ![s, s, 0]) / 4) *
        Real.sinh ((Real.sqrt 2 * s - 2 * waveRate 0 ![s, s, 0]) / 4) := by
    rw [upper_eq_cosh_k]
    have e1 : Real.sqrt 2 * (s / 2) = (Real.sqrt 2 * s + 2 * waveRate 0 ![s, s, 0]) / 4 +
        (Real.sqrt 2 * s - 2 * waveRate 0 ![s, s, 0]) / 4 := by ring
    have e2 : 2 * waveRate 0 ![s, s, 0] / 2 = (Real.sqrt 2 * s + 2 * waveRate 0 ![s, s, 0]) / 4 -
        (Real.sqrt 2 * s - 2 * waveRate 0 ![s, s, 0]) / 4 := by ring
    rw [e2]
    conv_lhs => rw [e1]
    rw [Real.cosh_add, Real.cosh_sub]
    ring
  have h6 : (s / 2) ^ 6 ≠ 0 := by have := hs.1; positivity
  have hs6 : s ^ 6 ≠ 0 := by have := hs.1; positivity
  have e3 : 2 * s ^ 2 = (Real.sqrt 2 * s) ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hD : qa 0 ![s, s, 0] * (Real.cosh (Real.sqrt 2 * (s / 2)) + upperRoot 0 ![s, s, 0]) + qb 0 ![s, s, 0] ≠ 0 :=
    fun h => hnD0 (by rw [h, neg_zero])
  have hsne : s ≠ 0 := hs.1.ne'
  simp only [Function.comp_apply, Pi.div_apply]
  rw [e3, hshell, hcc]
  generalize Real.sinh ((Real.sqrt 2 * s + 2 * waveRate 0 ![s, s, 0]) / 4) = A at hsp ⊢
  generalize Real.sinh ((Real.sqrt 2 * s - 2 * waveRate 0 ![s, s, 0]) / 4) = B at hsq ⊢
  generalize qa 0 ![s, s, 0] * (Real.cosh (Real.sqrt 2 * (s / 2)) + upperRoot 0 ![s, s, 0]) + qb 0 ![s, s, 0] = D at hD ⊢
  generalize 2 * waveRate 0 ![s, s, 0] = E
  field_simp
  ring

end

end RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum
