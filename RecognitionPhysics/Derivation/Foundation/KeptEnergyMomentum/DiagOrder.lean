import Mathlib
import RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum.AxisOrder

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum

open Filter Topology Finset

noncomputable section

def dgShell (c w : ℝ) : ℝ :=
  4 * (12 * c ^ 6 - 12 * c ^ 4 - 6 * c ^ 2 + 11) * w ^ 2 + 32 * c ^ 3 * w - 4 * (4 * c ^ 6 + 6 * c ^ 4 - 33 * c ^ 2 + 36)

theorem diag_dispersion (s w : ℝ) : dispersion 0 ![s, s, s] w = -dgShell (Real.cos (s / 2)) w := by
  have hs := Real.sin_sq_add_cos_sq (s / 2)
  have h2 : Real.sin s = 2 * Real.sin (s / 2) * Real.cos (s / 2) := by
    rw [← Real.sin_two_mul]
    ring_nf
  have h3 : Real.cos s = 2 * Real.cos (s / 2) ^ 2 - 1 := by
    rw [← Real.cos_two_mul]
    ring_nf
  simp only [dispersion, cosProd, cosSum, A0, A1, A2, dgShell, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons]
  rw [h2, h3]
  linear_combination (12 * Real.cos (s / 2) ^ 2 * (2 * Real.cos (s / 2) * w + 1) ^ 2) * hs

theorem disp_factor_upper (m : ℝ) (hm : -3 < m) (k : Fin 3 → ℝ) (w : ℝ) :
    dispersion m k w = (w - upperRoot m k) * (qa m k * (w + upperRoot m k) + qb m k) := by
  obtain ⟨-, -, hf⟩ := factors_explicit m hm k
  have hu := hf (upperRoot m k)
  rw [sub_self, mul_zero] at hu
  rw [disp_eq] at hu ⊢
  linear_combination hu

def dgWLo (y : ℝ) : ℝ := axCoshLo (3 * y)
def dgWHi (y : ℝ) : ℝ := axCoshHi (3 * y)

def dgTlo (y : ℝ) : ℝ := (1152/5) + (-16) * y ^ 1 + (-573521/16800) * y ^ 2 + (76813/4032) * y ^ 3 + (-3094627/1209600) * y ^ 4 + (-47205461/101606400) * y ^ 5 + (195878843/1219276800) * y ^ 6 + (-749666159/52254720000) * y ^ 7 + (686587/2612736000) * y ^ 8 + (-2246647/480090240000) * y ^ 9 + (-1961877191/1843546521600000) * y ^ 10 + (25040091617/11061279129600000) * y ^ 11 + (-21628714459/40633270272000000) * y ^ 12 + (7833557726647/111497693626368000000) * y ^ 13 + (-4922628634831/668986161758208000000) * y ^ 14 + (29518776676607/40139169705492480000000) * y ^ 15 + (-2808228131/39820604866560000000) * y ^ 16 + (302678772144719/50575353828920524800000000) * y ^ 17 + (-43235380394779/101150707657841049600000000) * y ^ 18 + (1542821000303/60690424594704629760000000) * y ^ 19 + (-46142843211931/36414254756822777856000000000) * y ^ 20 + (6545999272157/122351895982924533596160000000) * y ^ 21 + (-354616834814951/183527843974386800394240000000000) * y ^ 22 + (14719328538407/244703791965849067192320000000000) * y ^ 23 + (-1786806683387/1101167063846320802365440000000000) * y ^ 24 + (3518568740201/92498033363090947398696960000000000) * y ^ 25 + (-11474374145611/14799685338094551583791513600000000000) * y ^ 26 + (54786282529241/3995915041285528927623708672000000000000) * y ^ 27 + (-371754925943/1775962240571346190054981632000000000000) * y ^ 28 + (544170668011/198907770943990773286157942784000000000000) * y ^ 29 + (-30037804717/994538854719953866430789713920000000000000) * y ^ 30 + (365910331/1326051806293271821907719618560000000000000) * y ^ 31 + (-1339399/663025903146635910953859809280000000000000) * y ^ 32 + (297679/26521036125865436438154392371200000000000000) * y ^ 33 + (-377/8840345375288478812718130790400000000000000) * y ^ 34 + (1/11787127167051305083624174387200000000000000) * y ^ 35

def dgThi (y : ℝ) : ℝ := (1152/5) + (-16) * y ^ 1 + (-5734319/168000) * y ^ 2 + (1885771/99000) * y ^ 3 + (-338654581/133056000) * y ^ 4 + (-4285173997/9313920000) * y ^ 5 + (33819110581/223534080000) * y ^ 6 + (-722398846661/80472268800000) * y ^ 7 + (-98716402733/75442752000000) * y ^ 8 + (262280920257217/1115345645568000000) * y ^ 9 + (-12504255497627/1013950586880000000) * y ^ 10 + (-15678414625403/33460369367040000000) * y ^ 11 + (1813793555045401/12045732972134400000000) * y ^ 12 + (-5721930398972233/337280523219763200000000) * y ^ 13 + (936190275449323/809473255727431680000000) * y ^ 14 + (-367130755248027871/16027570463403147264000000000) * y ^ 15 + (-13216474780561183/2289652923343306752000000000) * y ^ 16 + (6501447024710473601/6731579594629321850880000000000) * y ^ 17 + (-81287910434033447/841447449328665231360000000000) * y ^ 18 + (487385333359429067/64623164108441489768448000000000) * y ^ 19 + (-1789329995438170351/3635052981099833799475200000000000) * y ^ 20 + (369133833853047386749/13435155818144985722860339200000000000) * y ^ 21 + (-177798133720875512233/134351558181449857228603392000000000000) * y ^ 22 + (35682214896283689571/644887479270959314697296281600000000000) * y ^ 23 + (-13024597143528309593/6448874792709593146972962816000000000000) * y ^ 24 + (263024047513309815251/4062791119407043682592966574080000000000000) * y ^ 25 + (-5105685491299476311/2785913910450544239492319936512000000000000) * y ^ 26 + (185211183968764434779/4022163208212973245767036908339200000000000000) * y ^ 27 + (-132725605920774214781/128709222662815143864545181066854400000000000000) * y ^ 28 + (13529696937685023787/655246951737968005128593649067622400000000000000) * y ^ 29 + (-144191613469030160819/389216689332352995046384627546167705600000000000000) * y ^ 30 + (18563894674166983319/3113733514658823960371077020369341644800000000000000) * y ^ 31 + (-20094517695793284301/233530013599411797027830776527700623360000000000000000) * y ^ 32 + (102849295919010558563/92477885385367071623020987504969446850560000000000000000) * y ^ 33 + (-131886144140096771/10275320598374119069224554167218827427840000000000000000) * y ^ 34 + (108217714363607861/822025647869929525537964333377506194227200000000000000000) * y ^ 35 + (-61225306938601/51376602991870595346122770836094137139200000000000000000) * y ^ 36 + (51654462960671/5480170985799530170253095555850041294848000000000000000000) * y ^ 37 + (-2111350605883/32881025914797181021518573335100247769088000000000000000000) * y ^ 38 + (2156421929/5845515718186165514936635259573377381171200000000000000000) * y ^ 39 + (-30344297/17536547154558496544809905778720132143513600000000000000000) * y ^ 40 + (440443/70146188618233986179239623114880528574054400000000000000000) * y ^ 41 + (-169/10628210396702119118066609562860686147584000000000000000000) * y ^ 42 + (1/46377645367427428878836114456119357734912000000000000000000) * y ^ 43

theorem dg_poly_lo (y : ℝ) : dgShell (axCosLo y) (dgWLo y) = y ^ 3 * dgTlo y := by
  unfold dgShell axCosLo dgWLo axCoshLo dgTlo
  ring

theorem dg_poly_hi (y : ℝ) : dgShell (axCosHi y) (dgWHi y) = y ^ 3 * dgThi y := by
  unfold dgShell axCosHi axCosLo dgWHi axCoshHi axCoshLo dgThi
  ring

theorem dgTlo_pos (y : ℝ) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) : 0 < dgTlo y := by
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
  have p26 := pow_le_one₀ (n := 26) hy0 hy1
  have q26 : 0 ≤ y ^ 26 := pow_nonneg hy0 26
  have p27 := pow_le_one₀ (n := 27) hy0 hy1
  have q27 : 0 ≤ y ^ 27 := pow_nonneg hy0 27
  have p28 := pow_le_one₀ (n := 28) hy0 hy1
  have q28 : 0 ≤ y ^ 28 := pow_nonneg hy0 28
  have p29 := pow_le_one₀ (n := 29) hy0 hy1
  have q29 : 0 ≤ y ^ 29 := pow_nonneg hy0 29
  have p30 := pow_le_one₀ (n := 30) hy0 hy1
  have q30 : 0 ≤ y ^ 30 := pow_nonneg hy0 30
  have p31 := pow_le_one₀ (n := 31) hy0 hy1
  have q31 : 0 ≤ y ^ 31 := pow_nonneg hy0 31
  have p32 := pow_le_one₀ (n := 32) hy0 hy1
  have q32 : 0 ≤ y ^ 32 := pow_nonneg hy0 32
  have p33 := pow_le_one₀ (n := 33) hy0 hy1
  have q33 : 0 ≤ y ^ 33 := pow_nonneg hy0 33
  have p34 := pow_le_one₀ (n := 34) hy0 hy1
  have q34 : 0 ≤ y ^ 34 := pow_nonneg hy0 34
  have p35 := pow_le_one₀ (n := 35) hy0 hy1
  have q35 : 0 ≤ y ^ 35 := pow_nonneg hy0 35
  unfold dgTlo
  linarith

theorem dg_mono_w (c w w' : ℝ) (hc : 0.95 ≤ c) (hc1 : c ≤ 1) (hw : 0 ≤ w) (hww : w ≤ w') : dgShell c w ≤ dgShell c w' := by
  unfold dgShell
  have hv : 0.9025 ≤ c ^ 2 := by nlinarith
  have hv1 : c ^ 2 ≤ 1 := by nlinarith
  have ha : 0 ≤ 4 * (12 * c ^ 6 - 12 * c ^ 4 - 6 * c ^ 2 + 11) := by
    have e : 12 * c ^ 6 - 12 * c ^ 4 - 6 * c ^ 2 + 11 = 12 * (c ^ 2) ^ 3 - 12 * (c ^ 2) ^ 2 - 6 * c ^ 2 + 11 := by ring
    rw [e]
    nlinarith [mul_nonneg (sub_nonneg.2 hv) (sub_nonneg.2 hv1), sq_nonneg (c ^ 2 - 1)]
  have hb : 0 ≤ 32 * c ^ 3 := by positivity
  have h1 : w ^ 2 ≤ w' ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left hww hb]

theorem dg_mono_c (c c' w : ℝ) (hc : 0.95 ≤ c) (hcc : c ≤ c') (hc1 : c' ≤ 1) (hw : 0 ≤ w) :
    dgShell c w ≤ dgShell c' w := by
  unfold dgShell
  set v := c ^ 2 with hvdef
  set v' := c' ^ 2 with hv'def
  have hv : 0.9025 ≤ v := by rw [hvdef]; nlinarith
  have hvv : v ≤ v' := by rw [hvdef, hv'def]; nlinarith
  have hv1 : v' ≤ 1 := by rw [hv'def]; nlinarith
  have ea : ∀ z : ℝ, 12 * z ^ 6 - 12 * z ^ 4 - 6 * z ^ 2 + 11 = 12 * (z ^ 2) ^ 3 - 12 * (z ^ 2) ^ 2 - 6 * z ^ 2 + 11 := by
    intro z; ring
  have ed : ∀ z : ℝ, 4 * z ^ 6 + 6 * z ^ 4 - 33 * z ^ 2 + 36 = 4 * (z ^ 2) ^ 3 + 6 * (z ^ 2) ^ 2 - 33 * z ^ 2 + 36 := by
    intro z; ring
  rw [ea c, ea c', ed c, ed c', ← hvdef, ← hv'def]
  have hA : 12 * v ^ 3 - 12 * v ^ 2 - 6 * v + 11 ≤ 12 * v' ^ 3 - 12 * v' ^ 2 - 6 * v' + 11 := by
    have e : (12 * v' ^ 3 - 12 * v' ^ 2 - 6 * v' + 11) - (12 * v ^ 3 - 12 * v ^ 2 - 6 * v + 11) =
        (v' - v) * (12 * (v' ^ 2 + v' * v + v ^ 2) - 12 * (v' + v) - 6) := by ring
    have h2 : 0 ≤ 12 * (v' ^ 2 + v' * v + v ^ 2) - 12 * (v' + v) - 6 := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.2 hvv) h2]
  have hD : 4 * v' ^ 3 + 6 * v' ^ 2 - 33 * v' + 36 ≤ 4 * v ^ 3 + 6 * v ^ 2 - 33 * v + 36 := by
    have e : (4 * v ^ 3 + 6 * v ^ 2 - 33 * v + 36) - (4 * v' ^ 3 + 6 * v' ^ 2 - 33 * v' + 36) =
        (v' - v) * (33 - 4 * (v' ^ 2 + v' * v + v ^ 2) - 6 * (v' + v)) := by ring
    have h2 : 0 ≤ 33 - 4 * (v' ^ 2 + v' * v + v ^ 2) - 6 * (v' + v) := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.2 hvv) h2]
  have hB : c ^ 3 ≤ c' ^ 3 := pow_le_pow_left₀ (by linarith) hcc 3
  have hw2 : 0 ≤ w ^ 2 := sq_nonneg w
  nlinarith [mul_le_mul_of_nonneg_right hA hw2, mul_le_mul_of_nonneg_right hB hw]

theorem dg_sqrt3_le : Real.sqrt 3 ≤ 2 := by
  rw [Real.sqrt_le_left (by norm_num)]
  norm_num

theorem diag_shell_bounds (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 0.3) :
    x ^ 6 * dgTlo (x ^ 2) ≤ dgShell (Real.cos x) (Real.cosh (Real.sqrt 3 * x)) ∧
      dgShell (Real.cos x) (Real.cosh (Real.sqrt 3 * x)) ≤ x ^ 6 * dgThi (x ^ 2) := by
  have hy0 : 0 ≤ x ^ 2 := sq_nonneg x
  have hy1 : x ^ 2 ≤ 1 := by nlinarith
  have hy9 : x ^ 2 ≤ 0.09 := by nlinarith
  have e3 : (Real.sqrt 3 * x) ^ 2 = 3 * x ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hs3 : 0 ≤ Real.sqrt 3 * x := mul_nonneg (Real.sqrt_nonneg 3) hx0
  have hs31 : |Real.sqrt 3 * x| ≤ 1 := by
    rw [abs_of_nonneg hs3]
    nlinarith [dg_sqrt3_le, Real.sqrt_nonneg 3]
  have hWlo : dgWLo (x ^ 2) ≤ Real.cosh (Real.sqrt 3 * x) := by
    have := axCosh_lower (Real.sqrt 3 * x)
    rw [e3] at this
    exact this
  have hWhi : Real.cosh (Real.sqrt 3 * x) ≤ dgWHi (x ^ 2) := by
    have := axCosh_upper (Real.sqrt 3 * x) hs31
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
  have hW0 : 0 ≤ dgWLo (x ^ 2) := by
    unfold dgWLo axCoshLo
    positivity
  constructor
  · have h1 := dg_mono_c (axCosLo (x ^ 2)) (Real.cos x) (Real.cosh (Real.sqrt 3 * x)) hcLo95 hclo
      (le_trans hchi hcHi1) (le_trans hW0 hWlo)
    have h2 := dg_mono_w (axCosLo (x ^ 2)) (dgWLo (x ^ 2)) (Real.cosh (Real.sqrt 3 * x)) hcLo95
      (le_trans hclo (le_trans hchi hcHi1)) hW0 hWlo
    rw [dg_poly_lo] at h2
    have e : (x ^ 2) ^ 3 = x ^ 6 := by ring
    rw [e] at h2
    linarith
  · have h1 := dg_mono_c (Real.cos x) (axCosHi (x ^ 2)) (Real.cosh (Real.sqrt 3 * x)) (le_trans hcLo95 hclo) hchi hcHi1
      (le_trans hW0 hWlo)
    have h2 := dg_mono_w (axCosHi (x ^ 2)) (Real.cosh (Real.sqrt 3 * x)) (dgWHi (x ^ 2)) (le_trans hcLo95 (le_trans hclo hchi))
      hcHi1 (le_trans hW0 hWlo) hWhi
    rw [dg_poly_hi] at h2
    have e : (x ^ 2) ^ 3 = x ^ 6 := by ring
    rw [e] at h2
    linarith

theorem diag_slower (s : ℝ) (h0 : 0 < s) (h1 : s ≤ 3 / 5) : 2 * waveRate 0 ![s, s, s] < Real.sqrt 3 * s := by
  have hpos : 0 ≤ Real.sqrt 3 * s := mul_nonneg (Real.sqrt_nonneg 3) h0.le
  rw [slower_iff 0 (by norm_num) _ _ hpos, diag_dispersion]
  have e : Real.sqrt 3 * s / 2 = Real.sqrt 3 * (s / 2) := by ring
  rw [e]
  obtain ⟨hlo, -⟩ := diag_shell_bounds (s / 2) (by linarith) (by linarith)
  have hT := dgTlo_pos ((s / 2) ^ 2) (sq_nonneg _) (by nlinarith)
  have h6 : 0 < (s / 2) ^ 6 := by positivity
  have := mul_pos h6 hT
  linarith

theorem upper_eq_cosh_k (k : Fin 3 → ℝ) : upperRoot 0 k = Real.cosh (2 * waveRate 0 k / 2) := by
  obtain ⟨-, hu, -⟩ := factors_explicit 0 (by norm_num) k
  have hupos : 0 < upperRoot 0 k := by linarith
  obtain ⟨-, hcosh, -, -⟩ := rate_spec (upperRoot 0 k) (by rw [abs_of_pos hupos]; exact hu)
  rw [abs_of_pos hupos] at hcosh
  rw [mul_div_cancel_left₀ _ (two_ne_zero)]
  exact hcosh.symm

theorem light_E_nonneg (k : Fin 3 → ℝ) : 0 ≤ 2 * waveRate 0 k := by
  obtain ⟨-, hu, -⟩ := factors_explicit 0 (by norm_num) k
  have hupos : 0 < upperRoot 0 k := by linarith
  have := (rate_spec (upperRoot 0 k) (by rw [abs_of_pos hupos]; exact hu)).1
  unfold waveRate
  linarith

theorem qa_diag_cont : Continuous (fun s : ℝ => qa 0 ![s, s, s]) := by
  unfold qa cosSum A0 A1 A2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
  fun_prop

theorem qb_diag_cont : Continuous (fun s : ℝ => qb 0 ![s, s, s]) := by
  unfold qb cosSum cosProd A0 A1 A2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
  fun_prop

theorem qa_diag_zero : qa 0 ![0, 0, 0] = -20 := by
  simp [qa, cosSum, A0, A1, A2]
  norm_num

theorem qb_diag_zero : qb 0 ![0, 0, 0] = -32 := by
  simp [qb, cosSum, cosProd, A0, A1, A2]
  norm_num

theorem diag_order :
    Tendsto (fun s : ℝ => (3 * s ^ 2 - (2 * waveRate 0 ![s, s, s]) ^ 2) / s ^ 6) (𝓝[>] 0) (𝓝 (2 / 5)) := by
  have hlt : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s ∧ s ≤ 3 / 5 := by
    have : Set.Ioc (0 : ℝ) (3 / 5) ∈ 𝓝[>] (0 : ℝ) := Ioc_mem_nhdsGT (by norm_num)
    filter_upwards [this] with s hs
    exact hs
  have hs0 : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hEt : Tendsto (fun s : ℝ => 2 * waveRate 0 ![s, s, s]) (𝓝[>] 0) (𝓝 0) := by
    have h3 : Tendsto (fun s : ℝ => Real.sqrt 3 * s) (𝓝[>] 0) (𝓝 0) := by simpa using hs0.const_mul (Real.sqrt 3)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3 (Eventually.of_forall (fun s => light_E_nonneg _)) ?_
    filter_upwards [hlt] with s hs
    exact (diag_slower s hs.1 hs.2).le
  have hE2 : Tendsto (fun s : ℝ => 2 * waveRate 0 ![s, s, s] / 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using hEt.div_const 2
  have hu : Tendsto (fun s : ℝ => upperRoot 0 ![s, s, s]) (𝓝[>] 0) (𝓝 1) := by
    have h := (Real.continuous_cosh.tendsto 0).comp hE2
    rw [Real.cosh_zero] at h
    refine h.congr (fun s => ?_)
    exact (upper_eq_cosh_k _).symm
  have hC : Tendsto (fun s : ℝ => Real.cosh (Real.sqrt 3 * (s / 2))) (𝓝[>] 0) (𝓝 1) := by
    have h : Continuous (fun s : ℝ => Real.cosh (Real.sqrt 3 * (s / 2))) := by fun_prop
    have := tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ)) (h.tendsto 0)
    simpa using this
  have hqa : Tendsto (fun s : ℝ => qa 0 ![s, s, s]) (𝓝[>] 0) (𝓝 (-20)) := by
    have := tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ)) (qa_diag_cont.tendsto 0)
    rwa [qa_diag_zero] at this
  have hqb : Tendsto (fun s : ℝ => qb 0 ![s, s, s]) (𝓝[>] 0) (𝓝 (-32)) := by
    have := tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ)) (qb_diag_cont.tendsto 0)
    rwa [qb_diag_zero] at this
  have hnD : Tendsto (fun s : ℝ => -(qa 0 ![s, s, s] * (Real.cosh (Real.sqrt 3 * (s / 2)) + upperRoot 0 ![s, s, s]) +
      qb 0 ![s, s, s])) (𝓝[>] 0) (𝓝 72) := by
    have := ((hqa.mul (hC.add hu)).add hqb).neg
    have e : -(-20 * (1 + 1) + -32 : ℝ) = 72 := by norm_num
    rw [e] at this
    exact this
  have hy : Tendsto (fun s : ℝ => (s / 2) ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous (fun s : ℝ => (s / 2) ^ 2) := by fun_prop
    have := tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ)) (h.tendsto 0)
    simpa using this
  have hTlo : Tendsto (fun s : ℝ => dgTlo ((s / 2) ^ 2)) (𝓝[>] 0) (𝓝 (1152 / 5)) := by
    have hcont : Continuous dgTlo := by unfold dgTlo; fun_prop
    have := (hcont.tendsto 0).comp hy
    have e : dgTlo 0 = 1152 / 5 := by unfold dgTlo; norm_num
    rw [e] at this
    exact this
  have hThi : Tendsto (fun s : ℝ => dgThi ((s / 2) ^ 2)) (𝓝[>] 0) (𝓝 (1152 / 5)) := by
    have hcont : Continuous dgThi := by unfold dgThi; fun_prop
    have := (hcont.tendsto 0).comp hy
    have e : dgThi 0 = 1152 / 5 := by unfold dgThi; norm_num
    rw [e] at this
    exact this
  have hF : Tendsto (fun s : ℝ => dgShell (Real.cos (s / 2)) (Real.cosh (Real.sqrt 3 * (s / 2))) / (s / 2) ^ 6) (𝓝[>] 0)
      (𝓝 (1152 / 5)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hTlo hThi ?_ ?_
    · filter_upwards [hlt] with s hs
      have h6 : 0 < (s / 2) ^ 6 := by have := hs.1; positivity
      rw [le_div_iff₀ h6]
      have := (diag_shell_bounds (s / 2) (by linarith [hs.1]) (by linarith [hs.2])).1
      linarith
    · filter_upwards [hlt] with s hs
      have h6 : 0 < (s / 2) ^ 6 := by have := hs.1; positivity
      rw [div_le_iff₀ h6]
      have := (diag_shell_bounds (s / 2) (by linarith [hs.1]) (by linarith [hs.2])).2
      linarith
  have hp : Tendsto (fun s : ℝ => (Real.sqrt 3 * s + 2 * waveRate 0 ![s, s, s]) / 4) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := ((hs0.const_mul (Real.sqrt 3)).add hEt).div_const 4
      simpa using this
    · filter_upwards [hlt] with s hs
      have := light_E_nonneg ![s, s, s]
      have h3 : 0 < Real.sqrt 3 * s := mul_pos (by positivity) hs.1
      show 0 < (Real.sqrt 3 * s + 2 * waveRate 0 ![s, s, s]) / 4
      linarith
  have hq : Tendsto (fun s : ℝ => (Real.sqrt 3 * s - 2 * waveRate 0 ![s, s, s]) / 4) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := ((hs0.const_mul (Real.sqrt 3)).sub hEt).div_const 4
      simpa using this
    · filter_upwards [hlt] with s hs
      have := diag_slower s hs.1 hs.2
      show 0 < (Real.sqrt 3 * s - 2 * waveRate 0 ![s, s, s]) / 4
      linarith
  have hrp := axSinh_ratio.comp hp
  have hrq := axSinh_ratio.comp hq
  have hlim := ((((hF.div hnD (by norm_num)).mul hrp).mul hrq).const_mul (8 / 64))
  have ev : (8 / 64 : ℝ) * (1152 / 5 / 72 * 1 * 1) = 2 / 5 := by norm_num
  rw [ev] at hlim
  refine hlim.congr' ?_
  filter_upwards [hlt] with s hs
  have hEs := diag_slower s hs.1 hs.2
  have hEn := light_E_nonneg ![s, s, s]
  have h3 : 0 < Real.sqrt 3 * s := mul_pos (by positivity) hs.1
  have hpp : 0 < (Real.sqrt 3 * s + 2 * waveRate 0 ![s, s, s]) / 4 := by linarith
  have hqq : 0 < (Real.sqrt 3 * s - 2 * waveRate 0 ![s, s, s]) / 4 := by linarith
  have hsp : Real.sinh ((Real.sqrt 3 * s + 2 * waveRate 0 ![s, s, s]) / 4) ≠ 0 := (Real.sinh_pos_iff.2 hpp).ne'
  have hsq : Real.sinh ((Real.sqrt 3 * s - 2 * waveRate 0 ![s, s, s]) / 4) ≠ 0 := (Real.sinh_pos_iff.2 hqq).ne'

  have hd := diag_dispersion s (Real.cosh (Real.sqrt 3 * (s / 2)))
  have hf := disp_factor_upper 0 (by norm_num) ![s, s, s] (Real.cosh (Real.sqrt 3 * (s / 2)))
  have hshell : dgShell (Real.cos (s / 2)) (Real.cosh (Real.sqrt 3 * (s / 2))) =
      (Real.cosh (Real.sqrt 3 * (s / 2)) - upperRoot 0 ![s, s, s]) *
        -(qa 0 ![s, s, s] * (Real.cosh (Real.sqrt 3 * (s / 2)) + upperRoot 0 ![s, s, s]) + qb 0 ![s, s, s]) := by
    linear_combination hd - hf

  have hnD0 : -(qa 0 ![s, s, s] * (Real.cosh (Real.sqrt 3 * (s / 2)) + upperRoot 0 ![s, s, s]) + qb 0 ![s, s, s]) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hshell
    obtain ⟨hlo, -⟩ := diag_shell_bounds (s / 2) (by linarith [hs.1]) (by linarith [hs.2])
    have hT := dgTlo_pos ((s / 2) ^ 2) (sq_nonneg _) (by nlinarith [hs.1, hs.2])
    have h6 : 0 < (s / 2) ^ 6 := by have := hs.1; positivity
    have := mul_pos h6 hT
    linarith
  have hcc : Real.cosh (Real.sqrt 3 * (s / 2)) - upperRoot 0 ![s, s, s] =
      2 * Real.sinh ((Real.sqrt 3 * s + 2 * waveRate 0 ![s, s, s]) / 4) *
        Real.sinh ((Real.sqrt 3 * s - 2 * waveRate 0 ![s, s, s]) / 4) := by
    rw [upper_eq_cosh_k]
    have e1 : Real.sqrt 3 * (s / 2) = (Real.sqrt 3 * s + 2 * waveRate 0 ![s, s, s]) / 4 +
        (Real.sqrt 3 * s - 2 * waveRate 0 ![s, s, s]) / 4 := by ring
    have e2 : 2 * waveRate 0 ![s, s, s] / 2 = (Real.sqrt 3 * s + 2 * waveRate 0 ![s, s, s]) / 4 -
        (Real.sqrt 3 * s - 2 * waveRate 0 ![s, s, s]) / 4 := by ring
    rw [e2]
    conv_lhs => rw [e1]
    rw [Real.cosh_add, Real.cosh_sub]
    ring
  have h6 : (s / 2) ^ 6 ≠ 0 := by have := hs.1; positivity
  have hs6 : s ^ 6 ≠ 0 := by have := hs.1; positivity
  have e3 : 3 * s ^ 2 = (Real.sqrt 3 * s) ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hD : qa 0 ![s, s, s] * (Real.cosh (Real.sqrt 3 * (s / 2)) + upperRoot 0 ![s, s, s]) + qb 0 ![s, s, s] ≠ 0 :=
    fun h => hnD0 (by rw [h, neg_zero])
  have hsne : s ≠ 0 := hs.1.ne'
  simp only [Function.comp_apply, Pi.div_apply]
  rw [e3, hshell, hcc]
  generalize Real.sinh ((Real.sqrt 3 * s + 2 * waveRate 0 ![s, s, s]) / 4) = A at hsp ⊢
  generalize Real.sinh ((Real.sqrt 3 * s - 2 * waveRate 0 ![s, s, s]) / 4) = B at hsq ⊢
  generalize qa 0 ![s, s, s] * (Real.cosh (Real.sqrt 3 * (s / 2)) + upperRoot 0 ![s, s, s]) + qb 0 ![s, s, s] = D at hD ⊢
  generalize 2 * waveRate 0 ![s, s, s] = E
  field_simp
  ring

end

end RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum
