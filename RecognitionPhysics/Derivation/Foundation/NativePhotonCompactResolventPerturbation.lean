import RecognitionPhysics.Derivation.Foundation.NativePhotonNeumannPerturbation
import RecognitionPhysics.Derivation.Foundation.NativePhotonPositiveRealResolvent
import Mathlib.Analysis.Normed.Operator.Compact
import Mathlib.Tactic

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonCompactResolventPerturbation

open LinearPMap NativePhotonNeumannPerturbation NativePhotonPositiveRealResolvent
open scoped InnerProductSpace Topology

noncomputable section

variable {E : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem positiveRealResolvent_congr
    (A B : E →ₗ.[ℂ] E) (hAB : A = B)
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (hposA : ∀ x : A.domain, 0 ≤ (inner ℂ (x : E) (A x)).re)
    (hposB : ∀ x : B.domain, 0 ≤ (inner ℂ (x : E) (B x)).re)
    (r : ℝ) (hr : 0 < r) :
    resolvent A hA hposA r hr = resolvent B hB hposB r hr := by
  subst B
  rfl

theorem perturbed_resolvent_eq_free_comp_neumann
    (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hpos : ∀ x : A.domain, 0 ≤ (inner ℂ (x : E) (A x)).re)
    (V : A.domain →ₗ[ℂ] E)
    (hP : IsSelfAdjoint (perturbed A V))
    (hPpos : ∀ x : (perturbed A V).domain,
      0 ≤ (inner ℂ (x : E) (perturbed A V x)).re)
    (r : ℝ) (hr : 0 < r)
    (T : E →L[ℂ] E)
    (hTapply : ∀ y, T y = V (inverseDomain A hA hpos r hr y))
    (hT : ‖T‖ < 1) :
    resolvent (perturbed A V) hP hPpos r hr =
      (resolvent A hA hpos r hr).comp (neumannInverse T hT) := by
  apply ContinuousLinearMap.ext
  intro f
  let w : E := neumannInverse T hT f
  let x : A.domain := inverseDomain A hA hpos r hr w
  have hfreeShift : A x + (r : ℂ) • (x : E) = w := by
    exact shift_resolvent_apply A hA hpos r hr w
  have hshift :
      perturbed A V x + (r : ℂ) • (x : E) = f := by
    change A x + V x + (r : ℂ) • (x : E) = f
    calc
      A x + V x + (r : ℂ) • (x : E) =
          (A x + (r : ℂ) • (x : E)) + V x := add_right_comm _ _ _
      _ = w + T w := by
        rw [hfreeShift, ← hTapply w]
      _ = f := one_add_neumannInverse_apply T hT f
  calc
    resolvent (perturbed A V) hP hPpos r hr f =
        resolvent (perturbed A V) hP hPpos r hr
          (perturbed A V x + (r : ℂ) • (x : E)) := by
      exact congrArg (resolvent (perturbed A V) hP hPpos r hr) hshift.symm
    _ = (x : E) := resolvent_shift_apply (perturbed A V) hP hPpos r hr x
    _ = resolvent A hA hpos r hr w := rfl
    _ = ((resolvent A hA hpos r hr).comp (neumannInverse T hT)) f := rfl

theorem perturbed_resolvent_isCompact_of_factorization
    (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hpos : ∀ x : A.domain, 0 ≤ (inner ℂ (x : E) (A x)).re)
    (V : A.domain →ₗ[ℂ] E)
    (hP : IsSelfAdjoint (perturbed A V))
    (hPpos : ∀ x : (perturbed A V).domain,
      0 ≤ (inner ℂ (x : E) (perturbed A V x)).re)
    (r : ℝ) (hr : 0 < r)
    (T : E →L[ℂ] E)
    (hTapply : ∀ y, T y = V (inverseDomain A hA hpos r hr y))
    (hT : ‖T‖ < 1)
    (hcompact : IsCompactOperator (resolvent A hA hpos r hr)) :
    IsCompactOperator (resolvent (perturbed A V) hP hPpos r hr) := by
  rw [perturbed_resolvent_eq_free_comp_neumann A hA hpos V hP hPpos r hr
    T hTapply hT]
  simpa only [ContinuousLinearMap.coe_comp'] using
    hcompact.comp_clm (neumannInverse T hT)

theorem resolvent_isCompact_of_one_shift
    (B : E →ₗ.[ℂ] E) (hB : IsSelfAdjoint B)
    (hBpos : ∀ x : B.domain, 0 ≤ (inner ℂ (x : E) (B x)).re)
    (r : ℝ) (hr : 0 < r)
    (hrCompact : IsCompactOperator (resolvent B hB hBpos r hr))
    (s : ℝ) (hs : 0 < s) :
    IsCompactOperator (resolvent B hB hBpos s hs) := by
  have heq :
      resolvent B hB hBpos s hs =
        resolvent B hB hBpos r hr +
          ((r - s : ℝ) : ℂ) •
            (resolvent B hB hBpos r hr).comp (resolvent B hB hBpos s hs) := by
    apply ContinuousLinearMap.ext
    intro y
    exact resolvent_parameter_identity B hB hBpos r s hr hs y
  rw [heq]
  exact hrCompact.add
    ((hrCompact.comp_clm (resolvent B hB hBpos s hs)).smul ((r - s : ℝ) : ℂ))

theorem perturbed_resolvent_isCompact_of_infinitesimal
    (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hpos : ∀ x : A.domain, 0 ≤ (inner ℂ (x : E) (A x)).re)
    (V : A.domain →ₗ[ℂ] E)
    (hInf : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
      ∀ x : A.domain, ‖V x‖ ≤ ε * ‖A x‖ + C * ‖(x : E)‖)
    (hP : IsSelfAdjoint (perturbed A V))
    (hPpos : ∀ x : (perturbed A V).domain,
      0 ≤ (inner ℂ (x : E) (perturbed A V x)).re)
    (hcompact : ∀ r : ℝ, ∀ hr : 0 < r,
      IsCompactOperator (resolvent A hA hpos r hr))
    (s : ℝ) (hs : 0 < s) :
    IsCompactOperator (resolvent (perturbed A V) hP hPpos s hs) := by
  obtain ⟨C, hC, hbound⟩ := hInf (1 / 4) (by norm_num)
  let r : ℝ := 4 * C + 1
  have hr : 0 < r := by dsimp [r]; positivity
  have hsmall : C * r⁻¹ < 1 / 4 := by
    rw [← div_eq_mul_inv]
    apply (div_lt_iff₀ hr).mpr
    dsimp [r]
    linarith
  let k : ℝ := 1 / 4 + C * r⁻¹
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hk1 : k < 1 := by dsimp [k]; linarith
  let Tlin : E →ₗ[ℂ] E := V.comp (inverseDomain A hA hpos r hr)
  have hTbound : ∀ y : E, ‖Tlin y‖ ≤ k * ‖y‖ := by
    intro y
    let x := inverseDomain A hA hpos r hr y
    have hAx := operator_norm_le_shift A hpos r hr.le x
    have hx := norm_le_inv_shift A hpos r hr x
    change ‖A (inverseDomain A hA hpos r hr y)‖ ≤
      ‖shiftLinear A r (inverseDomain A hA hpos r hr y)‖ at hAx
    rw [shift_inverseDomain] at hAx
    change ‖(inverseDomain A hA hpos r hr y : E)‖ ≤
      r⁻¹ * ‖shiftLinear A r (inverseDomain A hA hpos r hr y)‖ at hx
    rw [shift_inverseDomain] at hx
    change ‖V x‖ ≤ k * ‖y‖
    calc
      ‖V x‖ ≤ (1 / 4) * ‖A x‖ + C * ‖(x : E)‖ := hbound x
      _ ≤ (1 / 4) * ‖y‖ + C * (r⁻¹ * ‖y‖) :=
        add_le_add (mul_le_mul_of_nonneg_left hAx (by norm_num))
          (mul_le_mul_of_nonneg_left hx hC)
      _ = k * ‖y‖ := by dsimp [k]; ring
  let T : E →L[ℂ] E := Tlin.mkContinuous k hTbound
  have hT : ‖T‖ < 1 :=
    (ContinuousLinearMap.opNorm_le_bound T hk hTbound).trans_lt hk1
  have hTapply : ∀ y, T y = V (inverseDomain A hA hpos r hr y) := fun _ => rfl
  have hrCompact :
      IsCompactOperator (resolvent (perturbed A V) hP hPpos r hr) :=
    perturbed_resolvent_isCompact_of_factorization A hA hpos V hP hPpos
      r hr T hTapply hT (hcompact r hr)
  exact resolvent_isCompact_of_one_shift (perturbed A V) hP hPpos
    r hr hrCompact s hs

end
end RecognitionPhysics.Derivation.Foundation.NativePhotonCompactResolventPerturbation
