import RecognitionPhysics.Derivation.Foundation.NativePhotonCoupledOperator
import RecognitionPhysics.Derivation.Foundation.NativePhotonPositiveRealResolvent

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonFiniteModeCoupled
open LinearPMap NativePhotonNeumannPerturbation NativePhotonPositiveRealResolvent
open scoped InnerProductSpace
noncomputable section

section InfinitesimalPerturbation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem perturbed_isSelfAdjoint_of_infinitesimal
    (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hpos : ∀ x : A.domain, 0 ≤ (inner ℂ (x : E) (A x)).re)
    (V : A.domain →ₗ[ℂ] E)
    (hV : ∀ x y : A.domain, inner ℂ (V x) (y : E) = inner ℂ (x : E) (V y))
    (hInf : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
      ∀ x : A.domain, ‖V x‖ ≤ ε * ‖A x‖ + C * ‖(x : E)‖) :
    IsSelfAdjoint (perturbed A V) := by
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
  exact NativePhotonNeumannPerturbation.perturbed_isSelfAdjoint A V hA.dense_domain
    (NativePhotonCoupledOperator.selfAdjoint_formal A hA) hV
    (resolvent A hA hpos r hr) (resolvent_mem_domain A hA hpos r hr) r
    (shift_resolvent_apply A hA hpos r hr) T (fun _ => rfl) hT

end InfinitesimalPerturbation

end
end RecognitionPhysics.Derivation.Foundation.NativePhotonFiniteModeCoupled
