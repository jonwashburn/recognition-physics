import RecognitionPhysics.Derivation.Cost.Ndim.Uniqueness

namespace RecognitionPhysics.Derivation
namespace Cost
namespace Ndim
namespace FactorizationWeightGap

open Real

lemma sinh_abs_le_cosh_abs (t : ℝ) : sinh |t| ≤ cosh |t| := by
  have h := cosh_sub_sinh |t|
  have hexp : 0 ≤ Real.exp (-|t|) := (exp_pos _).le
  linarith [h]

lemma cosh_nonneg' (t : ℝ) : 0 ≤ cosh t :=
  le_trans (by norm_num : (0 : ℝ) ≤ 1) (one_le_cosh t)

lemma abs_cosh_sub_le_cosh_mul_of_lt {a b M : ℝ}
    (hM : 0 ≤ M) (hlt : a < b) (ha : |a| ≤ M) (hb : |b| ≤ M) :
    |cosh a - cosh b| ≤ cosh M * |a - b| := by
  have hcont : ContinuousOn cosh (Set.Icc a b) := continuous_cosh.continuousOn
  have hdiff : DifferentiableOn ℝ cosh (Set.Ioo a b) :=
    differentiable_cosh.differentiableOn
  obtain ⟨c, hc, hd⟩ := exists_deriv_eq_slope (f := cosh) hlt hcont hdiff
  have hderiv : deriv cosh c = sinh c := by simp [Real.deriv_cosh]
  have hb_sub_a : 0 < b - a := sub_pos.mpr hlt
  have hslope : sinh c = (cosh b - cosh a) / (b - a) := by
    simpa [hderiv] using hd
  have hEq : cosh b - cosh a = sinh c * (b - a) := by
    have hne : b - a ≠ 0 := hb_sub_a.ne'
    field_simp [hne] at hslope
    linarith
  have hcAbs : |c| ≤ M := by
    have hac : a ≤ c := le_of_lt hc.1
    have hcb : c ≤ b := le_of_lt hc.2
    have ha' := abs_le.mp ha
    have hb' := abs_le.mp hb
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hsinh_le : |sinh c| ≤ cosh M := by
    calc
      |sinh c| = sinh |c| := abs_sinh c
      _ ≤ cosh |c| := sinh_abs_le_cosh_abs c
      _ ≤ cosh M := by
            have : |(|c|)| ≤ |M| := by
              simpa [abs_abs, abs_of_nonneg hM] using hcAbs
            exact cosh_le_cosh.mpr this
  calc
    |cosh a - cosh b| = |cosh b - cosh a| := abs_sub_comm _ _
    _ = |sinh c * (b - a)| := by rw [hEq]
    _ = |sinh c| * |b - a| := by rw [abs_mul]
    _ ≤ cosh M * |a - b| := by
          rw [abs_sub_comm a b]
          gcongr

lemma abs_cosh_sub_le_cosh_mul {a b M : ℝ}
    (hM : 0 ≤ M) (ha : |a| ≤ M) (hb : |b| ≤ M) :
    |cosh a - cosh b| ≤ cosh M * |a - b| := by
  rcases lt_trichotomy a b with hlt | heq | hgt
  · exact abs_cosh_sub_le_cosh_mul_of_lt hM hlt ha hb
  · simp [heq]
  · have h := abs_cosh_sub_le_cosh_mul_of_lt hM hgt hb ha
    simpa [abs_sub_comm] using h

theorem factorization_weight_gap {n : ℕ}
    (α β : Vec n) (eps M : ℝ) (heps : 0 ≤ eps) (hM : 0 ≤ M)
    (F H : Vec n → ℝ)
    (hFfac : FactorsThrough F α)
    (hHfac : FactorsThrough H β)
    (hFforce : ∀ G : ℝ → ℝ,
      (∀ x : Vec n, F x = G (aggregate α x)) →
      (∀ {u : ℝ}, 0 < u → G u = Jcost u))
    (hHforce : ∀ G : ℝ → ℝ,
      (∀ x : Vec n, H x = G (aggregate β x)) →
      (∀ {u : ℝ}, 0 < u → G u = Jcost u))
    (x : Vec n)
    (hαM : |dot α (logVec x)| ≤ M)
    (hβM : |dot β (logVec x)| ≤ M)
    (hgap : |dot α (logVec x) - dot β (logVec x)| ≤ eps) :
    |F x - H x| ≤ cosh M * eps := by
  have _ := heps
  have hFeq : ∀ z, F z = JcostN α z :=
    forced_of_factorization F α hFfac hFforce
  have hHeq : ∀ z, H z = JcostN β z :=
    forced_of_factorization H β hHfac hHforce
  have hFcosh : F x = cosh (dot α (logVec x)) - 1 := by
    rw [hFeq, JcostN_eq_cosh_logsum]
  have hHcosh : H x = cosh (dot β (logVec x)) - 1 := by
    rw [hHeq, JcostN_eq_cosh_logsum]
  have habs :
      |F x - H x| =
        |cosh (dot α (logVec x)) - cosh (dot β (logVec x))| := by
    rw [hFcosh, hHcosh, sub_sub_sub_cancel_right]
  rw [habs]
  exact le_trans (abs_cosh_sub_le_cosh_mul hM hαM hβM)
    (mul_le_mul_of_nonneg_left hgap (cosh_nonneg' M))

end FactorizationWeightGap
end Ndim
end Cost
end RecognitionPhysics.Derivation
