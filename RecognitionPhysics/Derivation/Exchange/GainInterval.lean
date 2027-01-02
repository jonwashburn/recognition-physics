import RecognitionPhysics.Foundation.GoldenScaling
import RecognitionPhysics.Foundation.NativeReporting

/-!
# What squared gains does a two-account exchange realize?

The gain of a unit input is its output squared norm. We construct an input
for every value in a closed interval, including both endpoints. The interval
identifies the determinant modulus and the mean price. This also specifies
the positive ratio read by a calibrated comparison of a reversible exchange.
-/

namespace RecognitionPhysics.Derivation.Exchange.GainInterval

open Matrix
open RecognitionPhysics.Foundation NativeReporting GoldenScaling

noncomputable section

abbrev Pair := Fin 2 → ℂ

abbrev Exchange := Matrix (Fin 2) (Fin 2) ℂ

def sizeSq (v : Pair) := ∑ i, Complex.normSq (v i)

/-- All output squared norms on unit inputs. -/
def gains (A : Exchange) : Set ℝ :=
  {y | ∃ v : Pair, sizeSq v = 1 ∧ sizeSq (A *ᵥ v) = y}

theorem scale_size (t : ℝ) (v : Pair) :
    sizeSq ((t : ℂ) • v) = t ^ 2 * sizeSq v := by
  simp [sizeSq, Fin.sum_univ_two, Complex.normSq_mul, Complex.normSq_ofReal, sq, mul_add]

/-- The normalization does not change a squared gain ratio. -/
theorem of_nonzero (A : Exchange) (v : Pair) (y : ℝ) (hv : 0 < sizeSq v)
    (he : sizeSq (A *ᵥ v) = y * sizeSq v) : y ∈ gains A := by
  let t := (Real.sqrt (sizeSq v))⁻¹
  have ht : t ^ 2 * sizeSq v = 1 := by
    unfold t
    rw [inv_pow, Real.sq_sqrt hv.le, inv_mul_cancel₀ (ne_of_gt hv)]
  refine ⟨(t : ℂ) • v, (scale_size _ _).trans ht, ?_⟩
  rw [Matrix.mulVec_smul, scale_size, he, mul_left_comm, ht, mul_one]

def left (A : Exchange) := Complex.normSq (A 0 0) + Complex.normSq (A 1 0)

def right (A : Exchange) := Complex.normSq (A 0 1) + Complex.normSq (A 1 1)

/-- Mean squared output on the two unit coordinate vectors, minus one. -/
def price (A : Exchange) := (left A + right A) / 2 - 1

def crossTerm (A : Exchange) :=
  star (A 0 0) * A 0 1 + star (A 1 0) * A 1 1

theorem column_sum (A : Exchange) : left A + right A = 2 * (price A + 1) := by
  unfold price
  ring

theorem column_det (A : Exchange) :
    left A * right A - Complex.normSq (crossTerm A) = Complex.normSq A.det := by
  simp only [left, right, crossTerm, Matrix.det_fin_two, Complex.normSq_apply,
    Complex.star_def, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

theorem column_form (A : Exchange) (v : Pair) :
    sizeSq (A *ᵥ v) = left A * Complex.normSq (v 0) + right A * Complex.normSq (v 1) +
      2 * (star (v 0) * crossTerm A * v 1).re := by
  simp only [sizeSq, Fin.sum_univ_two, mulVec, dotProduct, left, right, crossTerm,
    Complex.normSq_apply, Complex.star_def, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

/-- Complete the square around the gain of the first coordinate. -/
theorem completed_square (A : Exchange) (v : Pair) (y : ℝ) :
    (y - left A) * (sizeSq (A *ᵥ v) - y * sizeSq v) =
      (Complex.normSq (crossTerm A) - (y - left A) * (y - right A)) *
        Complex.normSq (v 1) -
        Complex.normSq (((y - left A : ℝ) : ℂ) * v 0 - crossTerm A * v 1) := by
  rw [column_form]
  simp only [sizeSq, Fin.sum_univ_two, Complex.normSq_apply, Complex.star_def, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- If the second coordinate is absent the gain equals the left column gain.
Otherwise the completed square controls the sign. -/
theorem necessity {A : Exchange} {y : ℝ} (hy : y ∈ gains A) :
    (y - left A) * (y - right A) ≤ Complex.normSq (crossTerm A) := by
  obtain ⟨v, hv, he⟩ := hy
  by_cases hv1 : v 1 = 0
  · have hv0 : Complex.normSq (v 0) = 1 := by simpa [sizeSq, Fin.sum_univ_two, hv1] using hv
    rw [column_form, hv1, hv0] at he
    simp only [map_zero, mul_zero, Complex.zero_re, mul_one, add_zero] at he
    rw [he, sub_self, zero_mul]
    exact Complex.normSq_nonneg _
  have hvp := Complex.normSq_pos.mpr hv1
  have eq := completed_square A v y
  rw [he, hv, mul_one, sub_self, mul_zero] at eq
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left
    ((Complex.normSq_nonneg _).trans (le_of_eq (sub_eq_zero.mp eq.symm).symm)) hvp)

/-- Solve the completed square over the reals. In the nontrivial case the
unnormalized input is (crossTerm + √d, y − left). -/
theorem attainment (A : Exchange) (y : ℝ)
    (h : (y - left A) * (y - right A) ≤ Complex.normSq (crossTerm A)) :
    y ∈ gains A := by
  by_cases eq : y = left A
  · refine ⟨![1, 0], by simp [sizeSq, Fin.sum_univ_two], ?_⟩
    rw [column_form, eq]
    simp
  let d := Complex.normSq (crossTerm A) - (y - left A) * (y - right A)
  let b : ℂ := ((y - left A : ℝ) : ℂ)
  let v : Pair := ![crossTerm A + Real.sqrt d, b]
  have nz : y - left A ≠ 0 := sub_ne_zero.mpr eq
  have hb : b ≠ 0 := Complex.ofReal_ne_zero.mpr nz
  have hv : 0 < sizeSq v := by
    rw [sizeSq, Fin.sum_univ_two]
    exact add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) (Complex.normSq_pos.mpr hb)
  apply of_nonzero A v y hv
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (y - left A) * (sizeSq (A *ᵥ v) - y * sizeSq v) = 0 from ?_)).resolve_left nz
  have key : b * v 0 - crossTerm A * v 1 = (Real.sqrt d : ℂ) * b := by
    change b * (crossTerm A + Real.sqrt d) - crossTerm A * b = _
    ring
  rw [completed_square]
  change d * Complex.normSq b - Complex.normSq (b * v 0 - crossTerm A * v 1) = 0
  have hs : Complex.normSq (Real.sqrt d : ℂ) = d := by
    rw [Complex.normSq_ofReal, ← sq, Real.sq_sqrt (show 0 ≤ d from sub_nonneg.mpr h)]
  rw [key, Complex.normSq_mul, hs]
  exact sub_self _

/-- An exact test, including the singular and repeated-root cases. -/
theorem gain_iff (A : Exchange) (y : ℝ) :
    y ∈ gains A ↔ y ^ 2 - 2 * (price A + 1) * y + Complex.normSq A.det ≤ 0 := by
  rw [← column_sum A, ← column_det A]
  constructor
  · intro h
    nlinarith [necessity h]
  · intro h
    apply attainment
    nlinarith

/-- Half the width of the interval of squared gains. -/
def radius (A : Exchange) :=
  Real.sqrt ((price A + 1) ^ 2 - Complex.normSq A.det)

theorem radius_sq (A : Exchange) :
    radius A ^ 2 = (price A + 1) ^ 2 - Complex.normSq A.det := by
  apply Real.sq_sqrt
  have hc : (price A + 1) = (left A + right A) / 2 := by linarith [column_sum A]
  rw [hc, ← column_det]
  nlinarith [sq_nonneg (left A - right A), Complex.normSq_nonneg (crossTerm A)]

/-- Every intermediate gain occurs, even if the lower endpoint is zero. -/
theorem exact_interval (A : Exchange) :
    gains A = Set.Icc (price A + 1 - radius A) (price A + 1 + radius A) := by
  ext y
  have hr : 0 ≤ radius A := Real.sqrt_nonneg _
  rw [gain_iff, Set.mem_Icc]
  calc
    _ ↔ |y - (price A + 1)| ^ 2 ≤ radius A ^ 2 := by
      rw [sq_abs, radius_sq]
      constructor <;> intro h <;> linarith
    _ ↔ _ := by
      rw [sq_le_sq₀ (abs_nonneg _) hr, abs_le]
      constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

/-- The sum and product of the attained extremes are complete invariants
of the gain interval. -/
theorem endpoints_iff (A : Exchange) {u v : ℝ} (huv : u ≤ v) :
    gains A = Set.Icc u v ↔
      2 * (price A + 1) = u + v ∧ Complex.normSq A.det = u * v := by
  have hr : 0 ≤ radius A := Real.sqrt_nonneg _
  have he : (price A + 1 - radius A) * (price A + 1 + radius A) =
      Complex.normSq A.det := by linarith [radius_sq A]
  rw [exact_interval, Set.Icc_eq_Icc_iff (by linarith : price A + 1 - radius A ≤
    price A + 1 + radius A)]
  constructor
  · rintro ⟨rfl, rfl⟩
    exact ⟨by ring, he.symm⟩
  rintro ⟨h₁,h₂⟩
  have hc : price A + 1 = (u+v) / 2 := by linarith
  have hw : radius A = (v-u) / 2 := by
    apply (sq_eq_sq₀ hr (by linarith : 0 ≤ (v-u)/2)).mp
    rw [radius_sq, hc, h₂]
    ring
  constructor <;> linarith

/-- The determinant condition is necessary as well as sufficient for
reciprocal squared gains at the endpoints. -/
theorem reciprocal_iff (A : Exchange) {x : ℝ} (hx : 1 ≤ x) :
    gains A = Set.Icc x⁻¹ x ↔ Complex.normSq A.det = 1 ∧ price A = NativeReporting.Jcost x := by
  have hp : 0 < x := zero_lt_one.trans_le hx
  have hs : x⁻¹ ≤ x := (inv_le_one_of_one_le₀ hx).trans hx
  rw [endpoints_iff A hs, inv_mul_cancel₀ (ne_of_gt hp), NativeReporting.Jcost, and_comm]
  exact and_congr_right (fun _ => by constructor <;> intro h <;> linarith)

/-- Both bounds in the public comparison theorem are attained on unit inputs.
The result includes every value in between. -/
theorem reversible_interval (A : Exchange) (hd : Complex.normSq A.det = 1) :
    ∃ x : ℝ, 1 ≤ x ∧ price A = NativeReporting.Jcost x ∧ gains A = Set.Icc x⁻¹ x := by
  have hr : 0 ≤ radius A := Real.sqrt_nonneg _
  have hc : 0 ≤ price A + 1 := by
    have hl : 0 ≤ left A := add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
    have ht : 0 ≤ right A := add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
    linarith [column_sum A]
  have hh : (price A + 1 - radius A) * (price A + 1 + radius A) = 1 := by
    linarith [radius_sq A]
  let x := price A + 1 + radius A
  have hx : 1 ≤ x := by
    unfold x
    nlinarith [radius_sq A, sq_nonneg (radius A)]
  have he : price A + 1 - radius A = x⁻¹ := eq_inv_of_mul_eq_one_left hh
  have heq : gains A = Set.Icc x⁻¹ x := by rw [exact_interval, he]
  exact ⟨x,hx,((reciprocal_iff A hx).mp heq).2,heq⟩

/-- A calibrated native report at the proposed maximum. The supplied
calibration is a reporting coefficient, unrelated to gravitational coupling. -/
theorem calibrated_interval (A : Exchange) {x κ : ℝ} (hx : 1 ≤ x) (hκ : 0 < κ)
    (F : ℝ → ℝ) (hF : ReportsNativeLinear F κ) (hc : ContinuousOn F (Set.Ioi 0)) :
    gains A = Set.Icc x⁻¹ x ↔
      Complex.normSq A.det = 1 ∧ price A = (κ / 2) * F x := by
  rw [reported_normalized_cost_eq_jcost κ hκ F hF hc x (zero_lt_one.trans_le hx)]
  exact reciprocal_iff A hx

/-- Comparing a native report with the price at the actual maximum detects
the determinant condition without first knowing the minimum. -/
theorem report_at_maximum (A : Exchange) {x κ : ℝ}
    (hp : 0 < x) (hmax : IsGreatest (gains A) x) (hκ : 0 < κ)
    (F : ℝ → ℝ) (hF : ReportsNativeLinear F κ) (hc : ContinuousOn F (Set.Ioi 0)) :
    price A = (κ / 2) * F x ↔ Complex.normSq A.det = 1 := by
  rw [reported_normalized_cost_eq_jcost κ hκ F hF hc x hp]
  have hr : 0 ≤ radius A := Real.sqrt_nonneg _
  rw [exact_interval] at hmax
  have hu := hmax.unique (isGreatest_Icc (by linarith : price A + 1 - radius A ≤
    price A + 1 + radius A))
  have eq : x ^ 2 - 2 * (price A + 1) * x + Complex.normSq A.det = 0 := by
    rw [hu]
    linarith [radius_sq A]
  change price A = (x + x⁻¹) / 2 - 1 ↔ _
  constructor
  · intro e
    rw [e] at eq
    linarith [inv_mul_cancel₀ (ne_of_gt hp)]
  · intro e
    apply mul_right_cancel₀ (ne_of_gt hp)
    rw [e] at eq
    linarith [inv_mul_cancel₀ (ne_of_gt hp)]

/-- Unit shear and a diagonal comparison with the same one-step gain range. -/
def shear : Exchange := !![1, 1; 0, 1]

def stretch : Exchange := !![(φ : ℂ), 0; 0, ((φ⁻¹ : ℝ) : ℂ)]

theorem shear_price :
    shear.det = 1 ∧ price shear = 1 / 2 ∧ NativeReporting.Jcost (φ ^ 2) = 1 / 2 := by
  refine ⟨by simp [shear, det_fin_two], by norm_num [price, left, right, shear], ?_⟩
  have hp := zero_lt_one.trans phi_gt_one
  unfold NativeReporting.Jcost
  field_simp
  nlinarith [phi_equation, congrArg (fun t : ℝ => t ^ 2) phi_equation]

/-- The price of the shear is the normalized report at the maximum
squared gain. Feeding the amplitude ratio to the same report gives less. -/
theorem shear_reporting {κ : ℝ} (hκ : 0 < κ)
    (F : ℝ → ℝ) (hF : ReportsNativeLinear F κ) (hc : ContinuousOn F (Set.Ioi 0)) :
    (κ / 2) * F (φ ^ 2) = price shear ∧
    (κ / 2) * F φ = φ - 3 / 2 ∧ (κ / 2) * F φ < price shear := by
  have hp := zero_lt_one.trans phi_gt_one
  have hr := reported_normalized_cost_eq_jcost κ hκ F hF hc
  have hi : φ - 1 = φ⁻¹ := eq_inv_of_mul_eq_one_left (by nlinarith [phi_equation])
  rw [hr _ (pow_pos hp 2), hr _ hp, shear_price.2.2, shear_price.2.1]
  unfold NativeReporting.Jcost
  rw [← hi]
  exact ⟨rfl, by ring, by nlinarith [phi_equation, phi_gt_one]⟩

theorem stretch_price :
    stretch.det = 1 ∧ price stretch = price shear := by
  have hp := zero_lt_one.trans phi_gt_one
  constructor
  · simp [stretch, det_fin_two, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt hp))]
  rw [shear_price.2.1, ← shear_price.2.2, NativeReporting.Jcost]
  simp [stretch, price, left, right, Complex.normSq_ofReal, sq]

/-- Both exchanges have exactly the same one-step squared gains. -/
theorem same_interval :
    gains shear = Set.Icc (φ ^ 2)⁻¹ (φ ^ 2) ∧ gains stretch = gains shear := by
  have hx : 1 ≤ φ ^ 2 := by linarith [phi_equation, phi_gt_one]
  have e := (reciprocal_iff shear hx).mpr
    ⟨by rw [shear_price.1, Complex.normSq_one], shear_price.2.1.trans shear_price.2.2.symm⟩
  refine ⟨e, ?_⟩
  rw [e, reciprocal_iff stretch hx, stretch_price.1, Complex.normSq_one,
    stretch_price.2, shear_price.2.1, shear_price.2.2]
  exact ⟨rfl,rfl⟩

/-- Any upper bound on the unit sphere bounds every vector. -/
theorem bound_all (A : Exchange) {x : ℝ} (h : ∀ y ∈ gains A, y ≤ x) (v : Pair) :
    sizeSq (A *ᵥ v) ≤ x * sizeSq v := by
  by_cases hv : 0 < sizeSq v
  · exact (div_le_iff₀ hv).mp (h _ (of_nonzero A v _ hv
      (div_mul_cancel₀ _ (ne_of_gt hv)).symm))
  have z : v = 0 := by
    rw [sizeSq, Fin.sum_univ_two] at hv
    funext i
    fin_cases i
    · by_contra ne
      exact hv (add_pos_of_pos_of_nonneg (Complex.normSq_pos.mpr ne)
        (Complex.normSq_nonneg _))
    · by_contra ne
      exact hv (add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _)
        (Complex.normSq_pos.mpr ne))
  simp [z, sizeSq]

theorem shear_twice : gains (shear ^ 2) = Set.Icc (3 - Real.sqrt 8) (3 + Real.sqrt 8) := by
  have hp : price (shear ^ 2) = 2 := by
    norm_num [pow_two, shear, price, left, right, Matrix.mul_apply, Fin.sum_univ_two,
      Complex.normSq_apply]
  have hd : (shear ^ 2).det = 1 := by rw [det_pow, shear_price.1, one_pow]
  rw [exact_interval, radius, hp, hd, Complex.normSq_one]
  norm_num

/-- Every unit input falls short from step two onward. Optimizing the input
again for each power still fails to reach the geometric target. -/
theorem shear_shortfall (v : Pair) (hv : sizeSq v = 1) (n : ℕ) (hn : 2 ≤ n) :
    sizeSq ((shear ^ n) *ᵥ v) < (φ ^ n) ^ 2 := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h : sizeSq ((shear ^ 2) *ᵥ v) ∈ gains (shear ^ 2) := ⟨v,hv,rfl⟩
    rw [shear_twice] at h
    apply lt_of_le_of_lt h.2
    have hthree : Real.sqrt 8 < 3 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8)]
    have hphi : 3 / 2 < φ := by nlinarith [phi_equation, phi_gt_one]
    nlinarith [phi_equation, congrArg (fun t : ℝ => t ^ 2) phi_equation]
  | succ k _ ih =>
    have hu : ∀ y ∈ gains shear, y ≤ φ ^ 2 := by
      rw [same_interval.1]
      exact fun _ h => h.2
    rw [pow_succ', ← mulVec_mulVec, pow_succ' φ k, mul_pow]
    exact lt_of_le_of_lt (bound_all shear hu _)
      (mul_lt_mul_of_pos_left ih (pow_pos (zero_lt_one.trans phi_gt_one) _))

/-- One unit input to the stretch realizes the entire geometric sequence. -/
theorem stretch_orbit :
    ∃ v : Pair, sizeSq v = 1 ∧ ∀ n : ℕ, sizeSq ((stretch ^ n) *ᵥ v) = (φ ^ n) ^ 2 := by
  let v : Pair := ![1,0]
  have eq : ∀ n : ℕ, (stretch ^ n) *ᵥ v = ![((φ ^ n : ℝ) : ℂ),0] := by
    intro n
    induction n with
    | zero => simp [v]
    | succ k ih =>
      rw [pow_succ', ← mulVec_mulVec, ih]
      funext i
      fin_cases i <;> simp [stretch, mulVec, dotProduct, Fin.sum_univ_two, pow_succ']
  refine ⟨v, by simp [v, sizeSq, Fin.sum_univ_two], fun n => ?_⟩
  rw [eq]
  simp [sizeSq, Fin.sum_univ_two, Complex.normSq_ofReal, sq, mul_pow]

/-- The observable framework fixes a ratio of positive readings. If read as
an amplitude gain, it agrees with the shear maximum for one step. The same
shear cannot realize the subsequent ratios on a unit input. -/
theorem orbit_comparison {G : Type*} [AddCommGroup G]
    (F : ClosedObservableFramework) (base : F.S) (A : G →+ G)
    (R : AdditiveReading F A)
    (hpos : ∀ x : G, 0 < R.value x → 0 < R.value (A x))
    (hj : InitialCostlyJoin (orbitLevels F base)) (s : F.S) :
    let ratio := fun k => orbitLevels F s k / orbitLevels F s 0
    IsGreatest (gains shear) (ratio 1 ^ 2) ∧
    (∀ n : ℕ, 2 ≤ n → ∀ y ∈ gains (shear ^ n), y < ratio n ^ 2) ∧
    ∃ v : Pair, sizeSq v = 1 ∧ ∀ n : ℕ, sizeSq ((stretch ^ n) *ᵥ v) = ratio n ^ 2 := by
  intro ratio
  have he (k : ℕ) : ratio k = φ ^ k := by
    unfold ratio
    rw [levels_eq_phi_pow F base A R hpos hj s k, mul_div_cancel_right₀ _
      (ne_of_gt (orbitLevels_pos F s 0))]
  refine ⟨?_, ?_, ?_⟩
  · rw [he, pow_one, same_interval.1]
    have h : 1 ≤ φ ^ 2 := by linarith [phi_equation, phi_gt_one]
    exact isGreatest_Icc ((inv_le_one_of_one_le₀ h).trans h)
  · rintro n hn y ⟨v,hv,rfl⟩
    rw [he]
    exact shear_shortfall v hv n hn
  · obtain ⟨v,hv,hw⟩ := stretch_orbit
    exact ⟨v,hv,fun n => (hw n).trans (congrArg (fun a => a ^ 2) (he n)).symm⟩

end

end RecognitionPhysics.Derivation.Exchange.GainInterval
