import RecognitionPhysics.Derivation.Cost.Ndim.Core
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

namespace RecognitionPhysics.Derivation
namespace Cost
namespace Ndim

noncomputable section

def P00 (t : ℝ) : ℝ := (Real.cosh t + 1)⁻¹

def dP00 (t : ℝ) : ℝ := -(Real.sinh t) / (Real.cosh t + 1) ^ 2

def nablaP000 (t : ℝ) : ℝ :=
  -(Real.sinh t) * (Real.cosh t + 3) / (2 * (Real.cosh t + 1) ^ 2 * (Real.cosh t + 2))

def R0101Closed (t lam : ℝ) : ℝ :=
  -(lam * (Real.sinh t) ^ 2 * (lam * Real.cosh t + 1)) /
    (4 * (Real.cosh t) ^ 2 * (lam * Real.cosh t + lam + 1) ^ 2)

theorem hasDerivAt_P00 (t : ℝ) : HasDerivAt P00 (dP00 t) t := by
  have hc : HasDerivAt (fun x => Real.cosh x + 1) (Real.sinh t) t :=
    (Real.hasDerivAt_cosh t).add_const 1
  have hne : Real.cosh t + 1 ≠ 0 := ne_of_gt (by linarith [Real.cosh_pos t])
  simpa [P00, dP00] using hc.inv hne

theorem dP00_ne_zero (t : ℝ) (ht : t ≠ 0) : dP00 t ≠ 0 := by
  unfold dP00
  apply div_ne_zero
  · exact neg_ne_zero.mpr (Real.sinh_ne_zero.mpr ht)
  · exact pow_ne_zero 2 (ne_of_gt (by linarith [Real.cosh_pos t]))

theorem nablaP000_ne_zero (t : ℝ) (ht : t ≠ 0) : nablaP000 t ≠ 0 := by
  unfold nablaP000
  have hsinh_ne : Real.sinh t ≠ 0 := Real.sinh_ne_zero.mpr ht
  have hc3_ne : Real.cosh t + 3 ≠ 0 := ne_of_gt (by linarith [Real.cosh_pos t])
  apply div_ne_zero
  · exact mul_ne_zero (neg_ne_zero.mpr hsinh_ne) hc3_ne
  · have h1 : (0:ℝ) < Real.cosh t + 1 := by linarith [Real.cosh_pos t]
    have h2 : (0:ℝ) < Real.cosh t + 2 := by linarith [Real.cosh_pos t]
    positivity

theorem R0101Closed_neg (t lam : ℝ) (hlam : 0 < lam) (ht : t ≠ 0) :
    R0101Closed t lam < 0 := by
  unfold R0101Closed
  have hc : 0 < Real.cosh t := Real.cosh_pos t
  have hs_ne : Real.sinh t ≠ 0 := Real.sinh_ne_zero.mpr ht
  have hs2_pos : 0 < (Real.sinh t) ^ 2 := sq_pos_of_ne_zero hs_ne
  have h_lc1 : 0 < lam * Real.cosh t + 1 := by nlinarith
  have h_lc2 : 0 < lam * Real.cosh t + lam + 1 := by nlinarith
  have h_den : 0 < 4 * (Real.cosh t) ^ 2 * (lam * Real.cosh t + lam + 1) ^ 2 := by
    positivity
  have hpos : 0 < lam * (Real.sinh t) ^ 2 * (lam * Real.cosh t + 1) :=
    mul_pos (mul_pos hlam hs2_pos) h_lc1
  have h_num : -(lam * (Real.sinh t) ^ 2 * (lam * Real.cosh t + 1)) < 0 := by linarith
  exact div_neg_of_neg_of_pos h_num h_den

def P00Gen (a b t : ℝ) : ℝ := a ^ 2 / (a ^ 2 + b ^ 2 * Real.cosh t)

def dP00Gen (a b t : ℝ) : ℝ := -(a ^ 2 * b ^ 2 * Real.sinh t) / (a ^ 2 + b ^ 2 * Real.cosh t) ^ 2

def kappaGen (a b lam t : ℝ) : ℝ :=
  a ^ 2 * lam * Real.cosh (a * t) + b ^ 2 * lam * Real.cosh t * Real.cosh (a * t) + Real.cosh t

def nablaP000Gen (a b lam t : ℝ) : ℝ :=
  -(a ^ 2 * b ^ 2 * Real.sinh t) * (kappaGen a b lam t + Real.cosh t) /
    (2 * (a ^ 2 + b ^ 2 * Real.cosh t) ^ 2 * kappaGen a b lam t)

def R0101Gen (a b lam t : ℝ) : ℝ :=
  -(b ^ 2 * lam * (b ^ 2 * lam * Real.cosh (a * t) + 1)) *
    (Real.sinh t * (a * Real.sinh (a * t))) / (4 * kappaGen a b lam t ^ 2)

theorem kappaGen_pos (a b lam t : ℝ) (ha : a ≠ 0) (hlam : 0 < lam) :
    0 < kappaGen a b lam t := by
  unfold kappaGen
  have ha2 : 0 < a ^ 2 := by positivity
  have h1 : 0 ≤ a ^ 2 * lam * Real.cosh (a * t) := by positivity
  have h2 : 0 ≤ b ^ 2 * lam * Real.cosh t * Real.cosh (a * t) := by positivity
  have h3 : 0 < Real.cosh t := Real.cosh_pos t
  linarith

theorem sinh_cross_pos (a t : ℝ) (ha : a ≠ 0) (ht : t ≠ 0) :
    0 < Real.sinh t * (a * Real.sinh (a * t)) := by
  rcases ha.lt_or_gt with ha' | ha' <;> rcases ht.lt_or_gt with ht' | ht'
  · have hat : 0 < a * t := mul_pos_of_neg_of_neg ha' ht'
    have hsat : 0 < Real.sinh (a * t) := Real.sinh_pos_iff.mpr hat
    have hst : Real.sinh t < 0 := Real.sinh_neg_iff.mpr ht'
    have has : a * Real.sinh (a * t) < 0 := mul_neg_of_neg_of_pos ha' hsat
    exact mul_pos_of_neg_of_neg hst has
  · have hat : a * t < 0 := mul_neg_of_neg_of_pos ha' ht'
    have hsat : Real.sinh (a * t) < 0 := Real.sinh_neg_iff.mpr hat
    have hst : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht'
    have has : 0 < a * Real.sinh (a * t) := mul_pos_of_neg_of_neg ha' hsat
    exact mul_pos hst has
  · have hat : a * t < 0 := mul_neg_of_pos_of_neg ha' ht'
    have hsat : Real.sinh (a * t) < 0 := Real.sinh_neg_iff.mpr hat
    have hst : Real.sinh t < 0 := Real.sinh_neg_iff.mpr ht'
    have has : a * Real.sinh (a * t) < 0 := mul_neg_of_pos_of_neg ha' hsat
    exact mul_pos_of_neg_of_neg hst has
  · have hat : 0 < a * t := mul_pos ha' ht'
    have hsat : 0 < Real.sinh (a * t) := Real.sinh_pos_iff.mpr hat
    have hst : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht'
    have has : 0 < a * Real.sinh (a * t) := mul_pos ha' hsat
    exact mul_pos hst has

theorem hasDerivAt_P00Gen (a b t : ℝ) (ha : a ≠ 0) :
    HasDerivAt (P00Gen a b) (dP00Gen a b t) t := by
  have hc : HasDerivAt (fun x => a ^ 2 + b ^ 2 * Real.cosh x) (b ^ 2 * Real.sinh t) t := by
    have := (Real.hasDerivAt_cosh t).const_mul (b ^ 2)
    simpa using this.const_add (a ^ 2)
  have ha2 : (0:ℝ) < a ^ 2 := by positivity
  have hne : a ^ 2 + b ^ 2 * Real.cosh t ≠ 0 := by
    have : (0:ℝ) ≤ b ^ 2 * Real.cosh t := by positivity
    linarith
  have hnum : HasDerivAt (fun _ : ℝ => a ^ 2) 0 t := hasDerivAt_const t (a ^ 2)
  have := (hnum.div hc hne)
  simpa [P00Gen, dP00Gen, div_eq_mul_inv] using this |>.congr_deriv (by ring)

theorem dP00Gen_ne_zero (a b t : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (ht : t ≠ 0) :
    dP00Gen a b t ≠ 0 := by
  unfold dP00Gen
  have ha2 : (0:ℝ) < a ^ 2 := by positivity
  have hb2 : (0:ℝ) < b ^ 2 := by positivity
  apply div_ne_zero
  · exact neg_ne_zero.mpr
      (mul_ne_zero (mul_ne_zero (ne_of_gt ha2) (ne_of_gt hb2)) (Real.sinh_ne_zero.mpr ht))
  · have hpos : (0:ℝ) < a ^ 2 + b ^ 2 * Real.cosh t := by
      have : (0:ℝ) ≤ b ^ 2 * Real.cosh t := by positivity
      linarith
    exact pow_ne_zero 2 (ne_of_gt hpos)

theorem nablaP000Gen_ne_zero (a b lam t : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hlam : 0 < lam)
    (ht : t ≠ 0) : nablaP000Gen a b lam t ≠ 0 := by
  unfold nablaP000Gen
  have hkap : 0 < kappaGen a b lam t := kappaGen_pos a b lam t ha hlam
  have hc : 0 < Real.cosh t := Real.cosh_pos t
  have ha2 : (0:ℝ) < a ^ 2 := by positivity
  have hb2 : (0:ℝ) < b ^ 2 := by positivity
  have hden_block : (0:ℝ) < a ^ 2 + b ^ 2 * Real.cosh t := by
    have : (0:ℝ) ≤ b ^ 2 * Real.cosh t := by positivity
    linarith
  apply div_ne_zero
  · apply mul_ne_zero
    · exact neg_ne_zero.mpr
        (mul_ne_zero (mul_ne_zero (ne_of_gt ha2) (ne_of_gt hb2)) (Real.sinh_ne_zero.mpr ht))
    · exact ne_of_gt (by linarith)
  · exact ne_of_gt (by positivity)

theorem R0101Gen_neg (a b lam t : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hlam : 0 < lam)
    (ht : t ≠ 0) : R0101Gen a b lam t < 0 := by
  unfold R0101Gen
  have hkap : 0 < kappaGen a b lam t := kappaGen_pos a b lam t ha hlam
  have hden : 0 < 4 * kappaGen a b lam t ^ 2 := by positivity
  have hb2 : (0:ℝ) < b ^ 2 := by positivity
  have hfac1 : 0 < b ^ 2 * lam * (b ^ 2 * lam * Real.cosh (a * t) + 1) := by
    have hcoshpos : (0:ℝ) < Real.cosh (a * t) := Real.cosh_pos _
    have : (0:ℝ) < b ^ 2 * lam * Real.cosh (a * t) + 1 := by positivity
    positivity
  have hfac2 : 0 < Real.sinh t * (a * Real.sinh (a * t)) := sinh_cross_pos a t ha ht
  have hnum : -(b ^ 2 * lam * (b ^ 2 * lam * Real.cosh (a * t) + 1)) *
      (Real.sinh t * (a * Real.sinh (a * t))) < 0 := by
    have := mul_pos hfac1 hfac2
    linarith
  exact div_neg_of_neg_of_pos hnum hden

example (t lam : ℝ) : R0101Gen 1 1 lam t = R0101Closed t lam := by
  unfold R0101Gen R0101Closed kappaGen
  simp only [one_pow, one_mul]
  ring_nf

end

end Ndim
end Cost
end RecognitionPhysics.Derivation
