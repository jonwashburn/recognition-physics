import RecognitionPhysics.Derivation.Foundation.NativePhotonCausalLimit
import RecognitionPhysics.Derivation.Foundation.NativePhotonGroupVelocity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonFiniteResolutionShell

open NativePhotonDispersion NativePhotonCausalLimit
open scoped BigOperators
noncomputable section

lemma arsinh_lt_self {x : ℝ} (hx : 0 < x) : Real.arsinh x < x := by
  have h := Real.self_lt_sinh_iff.mpr (Real.arsinh_pos_iff.mpr hx)
  simpa only [Real.sinh_arsinh] using h

theorem frequency_lt_radial {CE : ℝ} (hCE : 0 < CE) (k : Momentum)
    (hk : 0 < latticeSymbol k) : frequency CE k < CE * radius k := by
  have hr : 0 < Real.sqrt (latticeSymbol k) := Real.sqrt_pos.mpr hk
  have ha := arsinh_lt_self (div_pos hr (by norm_num : (0 : ℝ) < 2))
  have hs := sqrt_symbol_le_radius k
  unfold frequency
  nlinarith [mul_lt_mul_of_pos_left ha (show 0 < 2 * CE by positivity),
    mul_le_mul_of_nonneg_left hs hCE.le]

theorem frequency_pos {CE : ℝ} (hCE : 0 < CE) (k : Momentum)
    (hk : 0 < latticeSymbol k) : 0 < frequency CE k := by
  unfold frequency
  exact mul_pos (mul_pos (by norm_num) hCE)
    (Real.arsinh_pos_iff.mpr (div_pos (Real.sqrt_pos.mpr hk) (by norm_num)))

def normalizedEnergy (a : ℝ) (p : Momentum) : ℝ :=
  frequency (1 / a) (fun j => a * p j)

theorem normalizedEnergy_nonneg {a : ℝ} (ha : 0 < a) (p : Momentum) :
    0 ≤ normalizedEnergy a p := frequency_nonneg (by positivity) _

theorem normalizedEnergy_pos_lt_radius {a : ℝ} (ha : 0 < a) (p : Momentum)
    (hp : 0 < latticeSymbol (fun j => a * p j)) :
    0 < normalizedEnergy a p ∧ normalizedEnergy a p < radius p := by
  constructor
  · exact frequency_pos (by positivity) _ hp
  · have h := frequency_lt_radial (show 0 < 1 / a by positivity) _ hp
    rw [radius_scale ha.le] at h
    simpa [normalizedEnergy, ne_of_gt ha] using h

theorem normalizedEnergy_error {a : ℝ} (ha : 0 < a) (p : Momentum) :
    0 ≤ radius p - normalizedEnergy a p ∧
      radius p - normalizedEnergy a p ≤ a ^ 2 * radius p ^ 3 / 8 := by
  obtain ⟨hl, hu⟩ := frequency_error (show 0 ≤ 1 / a by positivity)
    (fun j => a * p j)
  rw [radius_scale ha.le] at hl hu
  have he : (1 / a) * (a * radius p) = radius p := by field_simp
  have he3 : (1 / a) * (a * radius p) ^ 3 / 8 = a ^ 2 * radius p ^ 3 / 8 := by
    field_simp
  rw [he] at hl hu
  rw [he3] at hu
  exact ⟨hl, hu⟩

def minkowskiSquare (E : ℝ) (p : Momentum) : ℝ := E ^ 2 - radius p ^ 2

theorem normalized_shell_spacelike {a : ℝ} (ha : 0 < a) (p : Momentum)
    (hp : 0 < latticeSymbol (fun j => a * p j)) :
    minkowskiSquare (normalizedEnergy a p) p < 0 := by
  obtain ⟨hpos, hlt⟩ := normalizedEnergy_pos_lt_radius ha p hp
  unfold minkowskiSquare
  nlinarith [radius_nonneg p]

def boostEnergy (β E r : ℝ) : ℝ := (E - β * r) / Real.sqrt (1 - β ^ 2)

def boostParallel (β E r : ℝ) : ℝ := (r - β * E) / Real.sqrt (1 - β ^ 2)

def signReversingBeta (E r : ℝ) : ℝ := (E / r + 1) / 2

lemma signReversingBeta_bounds {E r : ℝ} (hE : 0 < E) (hEr : E < r) :
    0 < signReversingBeta E r ∧ signReversingBeta E r < 1 ∧
      E / r < signReversingBeta E r := by
  have hr : 0 < r := hE.trans hEr
  have hx : 0 < E / r := div_pos hE hr
  have hy : E / r < 1 := (div_lt_one hr).mpr hEr
  unfold signReversingBeta
  constructor
  · linarith
  constructor <;> linarith

lemma boost_denominator_pos {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    0 < Real.sqrt (1 - β ^ 2) := by
  apply Real.sqrt_pos.mpr
  nlinarith

theorem boost_preserves_minkowski {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (E r : ℝ) : boostEnergy β E r ^ 2 - boostParallel β E r ^ 2 = E ^ 2 - r ^ 2 := by
  have hd := boost_denominator_pos hβ0 hβ1
  have hs : Real.sqrt (1 - β ^ 2) ^ 2 = 1 - β ^ 2 :=
    Real.sq_sqrt (by nlinarith)
  unfold boostEnergy boostParallel
  rw [div_pow, div_pow, ← sub_div, hs]
  apply (div_eq_iff (by nlinarith : 1 - β ^ 2 ≠ 0)).mpr
  ring

theorem signReversingBoost_negative {E r : ℝ} (hE : 0 < E) (hEr : E < r) :
    boostEnergy (signReversingBeta E r) E r < 0 := by
  obtain ⟨hβ0, hβ1, hβr⟩ := signReversingBeta_bounds hE hEr
  have hr : 0 < r := hE.trans hEr
  have hn : E - signReversingBeta E r * r < 0 := by
    have h := (div_lt_iff₀ hr).mp hβr
    linarith
  exact div_neg_of_neg_of_pos hn (boost_denominator_pos hβ0.le hβ1)

theorem signReversingBeta_near_one {a : ℝ} (ha : 0 < a) (p : Momentum)
    (hp : 0 < latticeSymbol (fun j => a * p j)) :
    0 < 1 - signReversingBeta (normalizedEnergy a p) (radius p) ∧
      1 - signReversingBeta (normalizedEnergy a p) (radius p) ≤
        a ^ 2 * radius p ^ 2 / 16 := by
  obtain ⟨hE, hEr⟩ := normalizedEnergy_pos_lt_radius ha p hp
  have hr : 0 < radius p := hE.trans hEr
  have hβ := (signReversingBeta_bounds hE hEr).2.1
  refine ⟨by linarith, ?_⟩
  have he : 1 - signReversingBeta (normalizedEnergy a p) (radius p) =
      (radius p - normalizedEnergy a p) / (2 * radius p) := by
    unfold signReversingBeta
    field_simp
    ring
  rw [he]
  apply (div_le_iff₀ (by positivity : 0 < 2 * radius p)).mpr
  have hu := (normalizedEnergy_error ha p).2
  nlinarith

def boostedMomentum (β E : ℝ) (p : Momentum) : Momentum :=
  fun j => (boostParallel β E (radius p) / radius p) * p j

lemma boostParallel_pos {β E r : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hE : 0 < E) (hEr : E < r) : 0 < boostParallel β E r := by
  have hn : 0 < r - β * E := by nlinarith
  exact div_pos hn (boost_denominator_pos hβ0 hβ1)

lemma radius_boostedMomentum {β E : ℝ} (p : Momentum)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hE : 0 < E) (hEr : E < radius p) :
    radius (boostedMomentum β E p) = boostParallel β E (radius p) := by
  have hr : 0 < radius p := hE.trans hEr
  have hb := boostParallel_pos hβ0 hβ1 hE hEr
  unfold boostedMomentum
  rw [radius_scale (div_nonneg hb.le hr.le)]
  field_simp

theorem boostAlongMomentum_preserves_minkowski {β E : ℝ} (p : Momentum)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hE : 0 < E) (hEr : E < radius p) :
    minkowskiSquare (boostEnergy β E (radius p)) (boostedMomentum β E p) =
      minkowskiSquare E p := by
  unfold minkowskiSquare
  rw [radius_boostedMomentum p hβ0 hβ1 hE hEr]
  exact boost_preserves_minkowski hβ0 hβ1 E (radius p)

theorem normalized_shell_not_boost_closed {a : ℝ} (ha : 0 < a) (p : Momentum)
    (hp : 0 < latticeSymbol (fun j => a * p j)) :
    ∃ β : ℝ, 0 < β ∧ β < 1 ∧
      boostEnergy β (normalizedEnergy a p) (radius p) < 0 ∧
      minkowskiSquare (boostEnergy β (normalizedEnergy a p) (radius p))
        (boostedMomentum β (normalizedEnergy a p) p) =
        minkowskiSquare (normalizedEnergy a p) p ∧
      boostEnergy β (normalizedEnergy a p) (radius p) ≠
        normalizedEnergy a (boostedMomentum β (normalizedEnergy a p) p) := by
  obtain ⟨hE, hEr⟩ := normalizedEnergy_pos_lt_radius ha p hp
  let β := signReversingBeta (normalizedEnergy a p) (radius p)
  obtain ⟨hβ0, hβ1, _⟩ := signReversingBeta_bounds hE hEr
  have hneg := signReversingBoost_negative hE hEr
  refine ⟨β, hβ0, hβ1, hneg, ?_, ?_⟩
  · exact boostAlongMomentum_preserves_minkowski p hβ0.le hβ1 hE hEr
  · exact ne_of_lt (hneg.trans_le (normalizedEnergy_nonneg ha _))

def unitAxis : Momentum := ![1, 0, 0]

lemma unitAxis_in_brillouin : ∀ j, |unitAxis j| < Real.pi := by
  intro j
  fin_cases j <;> norm_num [unitAxis] <;> linarith [Real.pi_gt_three]

lemma unitAxis_positive_symbol : 0 < latticeSymbol unitAxis := by
  have he : unitAxis = NativePhotonGroupVelocity.axialMomentum (1 / 2) := by
    ext j
    fin_cases j <;> norm_num [unitAxis, NativePhotonGroupVelocity.axialMomentum]
  rw [he, NativePhotonGroupVelocity.latticeSymbol_axial]
  have hs : 0 < Real.sin (1 / 2 : ℝ) :=
    Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
  positivity

theorem interior_witness {a : ℝ} (ha : 0 < a) :
    ∃ p : Momentum, (∀ j, |a * p j| < Real.pi) ∧
      0 < latticeSymbol (fun j => a * p j) := by
  refine ⟨fun j => unitAxis j / a, ?_, ?_⟩
  · intro j
    have h : a * (unitAxis j / a) = unitAxis j := by field_simp
    rw [h]
    exact unitAxis_in_brillouin j
  · have h : (fun j => a * (unitAxis j / a)) = unitAxis := by
      ext j
      field_simp
    rw [h]
    exact unitAxis_positive_symbol

end
end RecognitionPhysics.Derivation.Foundation.NativePhotonFiniteResolutionShell
