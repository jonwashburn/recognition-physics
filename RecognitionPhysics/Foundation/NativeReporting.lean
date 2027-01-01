import Mathlib

/-!
# The cost determined by calibrated readings

Two population counts set the amplitudes of normalized adjacent pulses
half a cycle apart. The instrument measures the squared norm of the
residual in phase and at a quarter turn. It divides the first measurement
by a calibrated multiple of the difference between the two measurements.

We specify the eight-slot operation at the base point and prove its Fourier
action. This fixes the apparatus for the calculation. No spatial construction
of the apparatus is needed here. The final theorem assumes that the unknown
function reports the instrument on positive population ratios and is
continuous on positive inputs. An alteration at an irrational input explains
why agreement on population ratios alone does not suffice.
-/

set_option autoImplicit false

namespace RecognitionPhysics.Foundation.NativeReporting

open Filter
open scoped BigOperators Topology

noncomputable section

/-! ## The shift and its Fourier coordinates -/

variable {N : ℕ} [NeZero N]

abbrev Signal (N : ℕ) := ZMod N → ℂ

def shift : Signal N →ₗ[ℂ] Signal N where
  toFun f j := f (j+1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Negative-angle source convention; Mathlib's transform is unnormalized. -/
def coeff (f : Signal N) (k : ZMod N) : ℂ := ZMod.dft f (-k)

def root (k : ZMod N) : ℂ := ZMod.stdAddChar (-k)

def mode (k : ZMod N) : Signal N :=
  (ZMod.dft (N := N) (E := ℂ)).symm (Pi.single (-k) 1)

theorem coeff_ext {f g : Signal N} (h : ∀ k, coeff f k = coeff g k) : f = g := by
  apply (ZMod.dft (N := N) (E := ℂ)).injective
  funext k
  simpa only [coeff, neg_neg] using h (-k)

theorem coeff_add (f g : Signal N) (k : ZMod N) :
    coeff (f+g) k = coeff f k + coeff g k := by simp [coeff]

theorem coeff_smul (c : ℂ) (f : Signal N) (k : ZMod N) :
    coeff (c • f) k = c*coeff f k := by simp [coeff]

theorem coeff_sum {α : Type*} (s : Finset α) (f : α → Signal N) (k : ZMod N) :
    coeff (∑ a ∈ s, f a) k = ∑ a ∈ s, coeff (f a) k := by
  simp [coeff, map_sum]

theorem coeff_mode (j k : ZMod N) : coeff (mode k) j = if j = k then 1 else 0 := by
  simp [coeff, mode, Pi.single_apply, neg_inj]

theorem coeff_zero (k : ZMod N) : coeff (0 : Signal N) k = 0 := by simp [coeff]

/-- The actual index successor, by a finite sum reindexing. -/
theorem coeff_shift (f : Signal N) (k : ZMod N) :
    coeff (shift f) k = root k * coeff f k := by
  simp only [coeff, ZMod.dft_apply, smul_eq_mul, shift, LinearMap.coe_mk,
    AddHom.coe_mk, root, Finset.mul_sum]
  apply Fintype.sum_equiv (Equiv.addRight (1 : ZMod N))
  intro j
  simp only [Equiv.coe_addRight]
  rw [← mul_assoc, ← AddChar.map_add_eq_mul]
  congr 2
  ring

def squaredNorm (f : Signal N) : ℝ := ∑ j : ZMod N, Complex.normSq (f j)

theorem squaredNorm_smul (c : ℂ) (f : Signal N) :
    squaredNorm (c • f) = Complex.normSq c * squaredNorm f := by
  simp [squaredNorm, Complex.normSq_mul, Finset.mul_sum]

/-- Literal normalized adjacent operand, supported at ticks zero and one. -/
def left (a : ℂ) : Signal N :=
  (a / (Real.sqrt 2 : ℂ)) • (Pi.single 0 1 - Pi.single 1 1)

theorem coeff_sub (f g : Signal N) (k : ZMod N) :
    coeff (f-g) k = coeff f k - coeff g k := by simp [coeff]

theorem coeff_iterate (n : ℕ) (f : Signal N) (k : ZMod N) :
    coeff (((shift : Signal N → Signal N)^[n]) f) k = root k ^ n * coeff f k := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply', coeff_shift, ih, pow_succ]
      ring

theorem iterate_apply (n : ℕ) (f : Signal N) (j : ZMod N) :
    ((shift : Signal N → Signal N)^[n]) f j = f (j + (n : ZMod N)) := by
  induction n generalizing j with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      change ((shift : Signal N → Signal N)^[n]) f (j+1) = _
      rw [ih]
      congr 1
      push_cast
      ring

private theorem sqrt_two_ne_zero : (Real.sqrt 2 : ℂ) ≠ 0 := by
  exact_mod_cast Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)

theorem root_pow (k : ZMod N) (n : ℕ) :
    root k ^ n = ZMod.stdAddChar (-(n : ZMod N) * k) := by
  rw [root, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]
  congr 1
  ring

/-- Every nontrivial even clock has the same half-turn sign in its primitive mode. -/
theorem root_one_half (hN : 1 < N) (heven : 2 ∣ N) :
    root (1 : ZMod N) ^ (N/2) = -1 := by
  rw [root_pow, mul_one]
  have hhalf : 2 * (N/2) = N := Nat.mul_div_cancel' heven
  have hhalf_pos : 0 < N/2 := by omega
  have hhalf_lt : N/2 < N := by omega
  have hnz : ((N/2 : ℕ) : ZMod N) ≠ 0 := by
    intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt hhalf_lt] at hv
    simp only [ZMod.val_zero] at hv
    omega
  have hneq : ZMod.stdAddChar (-((N/2 : ℕ) : ZMod N)) ≠ 1 := by
    intro h
    apply hnz
    apply neg_eq_zero.mp
    apply ZMod.injective_stdAddChar
    simpa using h
  have hsq : ZMod.stdAddChar (-((N/2 : ℕ) : ZMod N)) ^ 2 = 1 := by
    rw [pow_two, ← AddChar.map_add_eq_mul]
    have hi : -((N/2 : ℕ) : ZMod N) + -((N/2 : ℕ) : ZMod N) = 0 := by
      have hc : (2 : ZMod N) * ((N/2 : ℕ) : ZMod N) = 0 := by
        have hc' : ((2 * (N/2) : ℕ) : ZMod N) = 0 := by
          rw [hhalf, ZMod.natCast_self]
        simpa only [Nat.cast_mul, Nat.cast_ofNat] using hc'
      linear_combination -hc
    rw [hi, AddChar.map_zero_eq_one]
  exact (sq_eq_one_iff.mp hsq).resolve_left hneq

def spectral (w : ZMod N → ℂ) : Signal N →ₗ[ℂ] Signal N where
  toFun f := ∑ k : ZMod N, (w k * coeff f k) • mode k
  map_add' f g := by
    simp only [coeff_add, mul_add, add_smul, Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [coeff_smul, RingHom.id_apply, Finset.smul_sum, smul_smul]
    congr 1
    funext k
    rw [mul_left_comm]

theorem coeff_spectral (w : ZMod N → ℂ) (f : Signal N) (k : ZMod N) :
    coeff (spectral w f) k = w k * coeff f k := by
  change coeff (∑ j : ZMod N, (w j * coeff f j) • mode j) k = _
  rw [coeff_sum]
  simp [coeff_smul, coeff_mode]

def phi : ℝ := (1 + Real.sqrt 5) / 2

/-- The half-cycle character is a genuine involution for every even N. -/
theorem half_root_sq (heven : 2 ∣ N) (k : ZMod N) :
    (root k ^ (N/2))^2 = 1 := by
  have hhalf : N/2*2 = N := by
    have h := Nat.mul_div_cancel' heven
    omega
  rw [← pow_mul, hhalf, root_pow, ZMod.natCast_self]
  simp

/-- The sum and difference channels have factors phi and -phi⁻¹. -/
def formationWeight (k : ZMod N) : ℂ :=
  if root k ^ (N/2) = -1 then (phi : ℂ) else -(phi : ℂ)⁻¹

def goldenFormation : Signal N →ₗ[ℂ] Signal N := spectral formationWeight

def normalizedFormation : Signal N →ₗ[ℂ] Signal N :=
  (phi : ℂ)⁻¹ • goldenFormation

/-! ## A real operation and its complex extension -/

abbrev RealSignal (N : ℕ) := ZMod N → ℝ

/-- Ordinary inclusion of the real register into its complexification. -/
def complexify : RealSignal N →ₗ[ℝ] Signal N where
  toFun f j := (f j : ℂ)
  map_add' f g := by ext j <;> simp
  map_smul' a f := by ext j <;> simp [Complex.real_smul]

/-- Two real coordinates mapped into actual real-valued cyclic signals. -/
def embed : ℂ →ₗ[ℝ] RealSignal N where
  toFun z j := (z * ZMod.stdAddChar (-j)).re
  map_add' z w := by
    funext j
    simp [add_mul]
  map_smul' a z := by
    funext j
    simp [smul_mul_assoc, Complex.smul_re] <;> ring

def realPart : Signal N →ₗ[ℝ] RealSignal N where
  toFun f j := (f j).re
  map_add' f g := by funext j; simp
  map_smul' a f := by funext j; simp [Complex.smul_re]

def realImpulse (k : ZMod N) : RealSignal N := Pi.single k 1

theorem realImpulse_expansion (f : RealSignal N) :
    (∑ k : ZMod N, f k • realImpulse k) = f := by
  funext j
  simp [realImpulse, Pi.single_apply]

theorem real_matrix_action (A : RealSignal N →ₗ[ℝ] RealSignal N)
    (f : RealSignal N) :
    A f = ∑ k : ZMod N, f k • A (realImpulse k) := by
  conv_lhs => rw [← realImpulse_expansion f]
  rw [map_sum]
  simp only [map_smul]

/-- Complex linearity follows from the finite real response matrix. -/
def complexExtension (A : RealSignal N →ₗ[ℝ] RealSignal N) :
    Signal N →ₗ[ℂ] Signal N where
  toFun f j := ∑ k : ZMod N, f k * (A (realImpulse k) j : ℂ)
  map_add' f g := by
    funext j
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c f := by
    funext j
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      Finset.mul_sum, mul_assoc]

/-- Exact agreement with the original operation on every real input. -/
theorem complexExtension_complexify (A : RealSignal N →ₗ[ℝ] RealSignal N)
    (f : RealSignal N) :
    complexExtension A (complexify f) = complexify (A f) := by
  funext j
  change (∑ k : ZMod N, (f k : ℂ) * (A (realImpulse k) j : ℂ)) = (A f j : ℂ)
  rw [real_matrix_action A f]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Complex.ofReal_sum, Complex.ofReal_mul]

theorem complex_decomposition (f : Signal N) :
    f = complexify (realPart f) +
      Complex.I • complexify (fun j => (f j).im) := by
  funext j
  apply Complex.ext <;>
    simp [complexify, realPart, Pi.smul_apply, smul_eq_mul,
      Complex.mul_re, Complex.mul_im]

/-- A complex-linear map is uniquely determined by its literal real inputs. -/
theorem complexLinear_ext (T U : Signal N →ₗ[ℂ] Signal N)
    (h : ∀ r : RealSignal N, T (complexify r) = U (complexify r)) : T = U := by
  apply LinearMap.ext
  intro f
  calc
    T f = T (complexify (realPart f) +
        Complex.I • complexify (fun j => (f j).im)) :=
      congrArg T (complex_decomposition f)
    _ = U (complexify (realPart f) +
        Complex.I • complexify (fun j => (f j).im)) := by
      rw [map_add, map_add, map_smul, map_smul, h, h]
    _ = U f := congrArg U (complex_decomposition f).symm

def operatorScalar (A : RealSignal N →ₗ[ℝ] RealSignal N) : ℂ :=
  ⟨A (embed (N := N) 1) 0, -(A (embed (N := N) Complex.I) 0)⟩

/-- Half of the residual scale on the channel fixed by a half-turn. -/
def c : ℝ := (1 + (phi⁻¹)^2) / 2

theorem c_pos : 0 < c := by
  unfold c
  positivity

/-- The real base operation written in time coordinates. -/
def grayBaseOperation : RealSignal 8 →ₗ[ℝ] RealSignal 8 where
  toFun f j := f j - c * (f j + f (j + 4))
  map_add' f g := by
    funext j
    simp only [Pi.add_apply]
    ring
  map_smul' a f := by
    funext j
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- The half-turn sign of each Fourier mode gives the explicit formula
for the operation on the entire eight-slot signal. -/
theorem normalizedFormation_time (f : Signal 8) :
    normalizedFormation f =
      f - (c : ℂ) • (f + ((shift : Signal 8 → Signal 8)^[4]) f) := by
  apply coeff_ext
  intro k
  simp only [normalizedFormation, goldenFormation, LinearMap.smul_apply,
    coeff_smul, coeff_spectral, coeff_sub, coeff_add, coeff_iterate, formationWeight]
  have hp : (phi : ℂ) ≠ 0 := by
    have h : 0 < phi := by unfold phi; positivity
    exact_mod_cast h.ne'
  have hh : (root k ^ (8 / 2 : ℕ)) ^ 2 = 1 := half_root_sq (by decide) k
  change (phi : ℂ)⁻¹ * ((if root k ^ (8 / 2 : ℕ) = -1 then (phi : ℂ)
      else -(phi : ℂ)⁻¹) * coeff f k) =
    coeff f k - (c : ℂ) * (coeff f k + root k ^ (8 / 2 : ℕ) * coeff f k)
  rcases sq_eq_one_iff.mp hh with h | h
  · rw [h, if_neg (by norm_num : (1 : ℂ) ≠ -1)]
    unfold c
    push_cast
    ring
  · rw [h, if_pos rfl]
    field_simp [hp] <;> ring

theorem normalizedFormation_apply (f : Signal 8) (j : ZMod 8) :
    normalizedFormation f j = f j - (c : ℂ) * (f j + f (j + 4)) := by
  rw [normalizedFormation_time]
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, iterate_apply,
    Nat.cast_ofNat]

/-- The real operation has the specified Fourier multiplier on every mode. -/
theorem grayBase_extension : complexExtension grayBaseOperation = normalizedFormation := by
  apply complexLinear_ext
  intro f
  rw [complexExtension_complexify]
  funext j
  rw [normalizedFormation_apply]
  change ((f j - c * (f j + f (j + 4)) : ℝ) : ℂ) = _
  simp [complexify]

/-- The two primitive quadratures determine the reference phase directly. -/
theorem grayBase_scalar : operatorScalar grayBaseOperation = 1 := by
  have hh : ZMod.stdAddChar (-(4 : ZMod 8)) = -1 := by
    have h := root_one_half (N := 8) (by decide) (by decide)
    rw [root_pow, mul_one] at h
    simpa using h
  have he (z : ℂ) : grayBaseOperation (embed z) 0 = z.re := by
    change (z * ZMod.stdAddChar (-(0 : ZMod 8))).re -
      c * ((z * ZMod.stdAddChar (-(0 : ZMod 8))).re +
        (z * ZMod.stdAddChar (-(0 + 4 : ZMod 8))).re) = z.re
    simp [hh]
  apply Complex.ext <;> simp [operatorScalar, he]

def relativeFormationResidual (A : RealSignal 8 →ₗ[ℝ] RealSignal 8) :
    Signal 8 →ₗ[ℂ] Signal 8 :=
  operatorScalar A • LinearMap.id - complexExtension A

abbrev residual := relativeFormationResidual grayBaseOperation

theorem residual_apply (f : Signal 8) (j : ZMod 8) :
    residual f j = (c : ℂ) * (f j + f (j + 4)) := by
  rw [residual, relativeFormationResidual, grayBase_scalar, grayBase_extension,
    one_smul, LinearMap.sub_apply, LinearMap.id_apply, Pi.sub_apply,
    normalizedFormation_apply]
  ring

/-! ## The source pulses and their measured energies -/

def sourceLeft : Signal 8 := left 1
def sourceRight : Signal 8 := -((shift : Signal 8 → Signal 8)^[4]) sourceLeft

theorem residual_opposite : residual sourceRight = -residual sourceLeft := by
  funext j
  have hj : j + 4 + 4 = j := by
    rw [add_assoc, show (4 : ZMod 8) + 4 = 0 by decide, add_zero]
  simp only [Pi.neg_apply, residual_apply, sourceRight, iterate_apply,
    Nat.cast_ofNat, hj]
  ring

theorem residual_nonzero : residual sourceLeft ≠ 0 := by
  have h4 : (4 : ZMod 8) ≠ 0 := by decide
  have h41 : (4 : ZMod 8) ≠ 1 := by decide
  have h0 : (0 : ZMod 8) ≠ 1 := by decide
  have hc : (c : ℂ) ≠ 0 := by exact_mod_cast c_pos.ne'
  intro h
  have hz := congrFun h 0
  rw [residual_apply] at hz
  simp [sourceLeft, left, Pi.single_apply, h4, h41, h0,
    Ne.symm h4, Ne.symm h41, Ne.symm h0, hc, sqrt_two_ne_zero] at hz

def scale : ℝ := squaredNorm (residual sourceLeft)

theorem scale_pos : 0 < scale := by
  have hex : ∃ j, residual sourceLeft j ≠ 0 := by
    by_contra h
    apply residual_nonzero
    funext j
    exact Classical.byContradiction (fun hn => h ⟨j, hn⟩)
  obtain ⟨j, hj⟩ := hex
  exact Finset.sum_pos' (fun i _ => Complex.normSq_nonneg _) ⟨j, Finset.mem_univ _,
    Complex.normSq_pos.mpr hj⟩

def encode (a b : ℝ) (z : ℂ) : Signal 8 :=
  (a : ℂ) • sourceLeft + (z * (b : ℂ)) • sourceRight

/-- The finite sum is the square of the Euclidean norm of this signal. -/
theorem squaredNorm_eq_l2 (f : Signal 8) :
    squaredNorm f = ‖(WithLp.toLp 2 f : EuclideanSpace ℂ (ZMod 8))‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [squaredNorm, PiLp.toLp_apply, Complex.normSq_eq_norm_sq]

def encodedEnergy (a b : ℝ) (z : ℂ) : ℝ :=
  squaredNorm (residual (encode a b z))

theorem normSq_operand_difference (A B : ℝ) (z : ℂ) (hz : Complex.normSq z = 1) :
    Complex.normSq ((A : ℂ)-z*(B : ℂ)) = A^2+B^2-2*A*B*z.re := by
  have hu : z.re^2+z.im^2 = 1 := by
    simpa only [Complex.normSq_apply, pow_two] using hz
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  calc
    _ = A^2+(z.re^2+z.im^2)*B^2-2*A*B*z.re := by ring
    _ = _ := by rw [hu, one_mul]

theorem encodedEnergy_eq (a b : ℝ) (z : ℂ) (hz : Complex.normSq z = 1) :
    encodedEnergy a b z = (a ^ 2 + b ^ 2 - 2 * a * b * z.re) * scale := by
  have he : residual (encode a b z) =
      ((a : ℂ) - z * (b : ℂ)) • residual sourceLeft := by
    rw [encode, map_add, map_smul, map_smul, residual_opposite, smul_neg, sub_smul,
      sub_eq_add_neg]
  rw [encodedEnergy, he, squaredNorm_smul, normSq_operand_difference a b z hz, scale]

/-! ## Calibration and literal reporting -/

/-- The reference reads the phase contrast on the same two inputs. -/
def unitProgram (κ a b : ℝ) : ℝ :=
  (κ / 2) * (encodedEnergy a b Complex.I + (-1) * encodedEnergy a b 1)

theorem unitProgram_eq (κ a b : ℝ) :
    unitProgram κ a b = κ * a * b * scale := by
  rw [unitProgram, encodedEnergy_eq a b Complex.I (by norm_num [Complex.normSq_apply]),
    encodedEnergy_eq a b 1 (by norm_num), Complex.I_re, Complex.one_re]
  ring

theorem reference_positive {κ a b : ℝ} (hκ : 0 < κ) (ha : 0 < a) (hb : 0 < b) :
    0 < unitProgram κ a b := by
  rw [unitProgram_eq]
  exact mul_pos (mul_pos (mul_pos hκ ha) hb) scale_pos

def ratioMeter (d r : ℝ) : ℝ := d / r

def ReportsNativeLinear (F : ℝ → ℝ) (κ : ℝ) : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b →
    F ((a : ℝ) / (b : ℝ)) = ratioMeter (encodedEnergy a b 1) (unitProgram κ a b)

def Jcost (x : ℝ) : ℝ := (x + x⁻¹) / 2 - 1

theorem meter_eq_jcost {κ a b : ℝ} (hκ : 0 < κ) (ha : 0 < a) (hb : 0 < b) :
    (κ / 2) * ratioMeter (encodedEnergy a b 1) (unitProgram κ a b) = Jcost (a / b) := by
  rw [ratioMeter, unitProgram_eq, encodedEnergy_eq a b 1 (by norm_num),
    Complex.one_re, Jcost, inv_div]
  field_simp [scale_pos.ne', hκ.ne', ha.ne', hb.ne'] <;> ring

theorem jcost_reports : ReportsNativeLinear Jcost 2 := by
  intro a b ha hb
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  simpa using (meter_eq_jcost (by norm_num : (0 : ℝ) < 2) ha' hb').symm

/-! ## Completion from population ratios -/

private theorem positive_rat_as_naturals (r : ℚ) (hr : 0 < r) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ (r : ℝ) = (a : ℝ) / (b : ℝ) := by
  have hnum : 0 < r.num := Rat.num_pos.mpr hr
  refine ⟨r.num.toNat, r.den, by omega, r.den_pos, ?_⟩
  have hn : (r.num.toNat : ℝ) = (r.num : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hnum.le
  rw [hn, Rat.cast_def]

/-- Equality on literal positive population ratios completes by continuity. -/
theorem eq_on_positive_of_native_ratios (F G : ℝ → ℝ)
    (hF : ContinuousOn F (Set.Ioi (0 : ℝ)))
    (hG : ContinuousOn G (Set.Ioi (0 : ℝ)))
    (hnative : ∀ a b : ℕ, 0 < a → 0 < b →
      F ((a : ℝ) / (b : ℝ)) = G ((a : ℝ) / (b : ℝ))) :
    ∀ x : ℝ, 0 < x → F x = G x := by
  intro x hx
  obtain ⟨r, _, hxr, hr⟩ := Real.exists_seq_rat_strictAnti_tendsto x
  have heq (n : ℕ) : F (r n : ℝ) = G (r n : ℝ) := by
    have hrpos : (0 : ℚ) < r n := by
      exact_mod_cast hx.trans (hxr n)
    obtain ⟨a, b, ha, hb, hab⟩ := positive_rat_as_naturals (r n) hrpos
    rw [hab]
    exact hnative a b ha hb
  have hFt : Tendsto (fun n => F (r n : ℝ)) atTop (𝓝 (F x)) :=
    ((hF x hx).continuousAt (isOpen_Ioi.mem_nhds hx)).tendsto.comp hr
  have hGt : Tendsto (fun n => G (r n : ℝ)) atTop (𝓝 (G x)) :=
    ((hG x hx).continuousAt (isOpen_Ioi.mem_nhds hx)).tendsto.comp hr
  have hseq : (fun n => F (r n : ℝ)) = (fun n => G (r n : ℝ)) := funext heq
  rw [hseq] at hFt
  exact tendsto_nhds_unique hFt hGt

theorem jcost_continuousOn : ContinuousOn Jcost (Set.Ioi (0 : ℝ)) := by
  have hinv : ContinuousOn (fun x : ℝ => x⁻¹) (Set.Ioi (0 : ℝ)) :=
    ContinuousOn.inv₀ continuousOn_id (fun x hx => ne_of_gt hx)
  exact ((continuousOn_id.add hinv).div_const 2).sub continuousOn_const

/-- A positive reference calibration determines the overall factor. -/
theorem reported_normalized_cost_eq_jcost (κ : ℝ) (hκ : 0 < κ) (F : ℝ → ℝ)
    (hreport : ReportsNativeLinear F κ)
    (hcont : ContinuousOn F (Set.Ioi (0 : ℝ))) :
    ∀ x : ℝ, 0 < x → (κ / 2) * F x = Jcost x := by
  apply eq_on_positive_of_native_ratios (fun x => (κ / 2) * F x) Jcost
    (continuousOn_const.mul hcont) jcost_continuousOn
  intro a b ha hb
  rw [hreport a b ha hb]
  exact meter_eq_jcost hκ (by exact_mod_cast ha) (by exact_mod_cast hb)

/-- At calibration two, every continuous report is exactly the canonical cost
on the positive real axis. -/
theorem recognition_science_unit_reporting (F : ℝ → ℝ)
    (hreport : ReportsNativeLinear F 2)
    (hcont : ContinuousOn F (Set.Ioi (0 : ℝ))) :
    ∀ x : ℝ, 0 < x → F x = Jcost x := by
  simpa using reported_normalized_cost_eq_jcost 2 (by norm_num) F hreport hcont

/-- Changing a positive irrational value leaves every literal report intact. -/
theorem native_reporting_allows_irrational_alteration {G : ℝ → ℝ} {κ : ℝ}
    (hreport : ReportsNativeLinear G κ)
    (x₀ : ℝ) (hx₀ : 0 < x₀) (hirr : Irrational x₀) :
    ∃ F : ℝ → ℝ, ReportsNativeLinear F κ ∧
      ∃ x : ℝ, 0 < x ∧ F x ≠ G x := by
  classical
  let F : ℝ → ℝ := fun x => if x = x₀ then G x + 1 else G x
  refine ⟨F, ?_, x₀, hx₀, ?_⟩
  · intro a b ha hb
    have hne : (a : ℝ) / (b : ℝ) ≠ x₀ := by
      intro h
      apply hirr.ne_rational (a : ℤ) (b : ℤ)
      simpa only [Int.cast_natCast] using h.symm
    simpa only [F, if_neg hne] using hreport a b ha hb
  · dsimp [F]
    simp only [ite_true]
    linarith

end

end RecognitionPhysics.Foundation.NativeReporting
