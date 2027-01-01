import RecognitionPhysics.Derivation.Foundation.NativeSelfAdjointRegularization

noncomputable section
namespace RecognitionPhysics.Derivation.Foundation.NativeSelfAdjointCommutation

open RecognitionPhysics.Foundation.NativeSelfAdjointResolvent NativeSelfAdjointRegularization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem resolvent_identity (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (r s : ℝ) (hr : r ≠ 0) (hs : s ≠ 0) :
    resolvent A hA r hr - resolvent A hA s hs =
      (Complex.I * ((s - r : ℝ) : ℂ)) •
        (resolvent A hA r hr * resolvent A hA s hs) := by
  apply ContinuousLinearMap.ext
  intro x
  have hi := shift_resolvent A hA s hs x
  have hj := resolvent_shift A hA r hr (inverseDomain A hA s hs x)
  have he : A (inverseDomain A hA s hs x) =
      x - (Complex.I * (s : ℂ)) • resolvent A hA s hs x := eq_sub_of_add_eq hi
  simp only [inverseDomain_coe, he, map_add, map_sub, map_smul] at hj
  change resolvent A hA r hr x - resolvent A hA s hs x =
    (Complex.I * ((s - r : ℝ) : ℂ)) •
      resolvent A hA r hr (resolvent A hA s hs x)
  calc
    _ = resolvent A hA r hr x -
        (resolvent A hA r hr x -
          (Complex.I * (s : ℂ)) • resolvent A hA r hr (resolvent A hA s hs x) +
          (Complex.I * (r : ℂ)) • resolvent A hA r hr (resolvent A hA s hs x)) :=
      congrArg (fun y : E => resolvent A hA r hr x - y) hj.symm
    _ = (Complex.I * (s : ℂ)) • resolvent A hA r hr (resolvent A hA s hs x) -
        (Complex.I * (r : ℂ)) • resolvent A hA r hr (resolvent A hA s hs x) := by
      abel
    _ = _ := by rw [← sub_smul, Complex.ofReal_sub, mul_sub]

theorem resolvent_commute (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (r s : ℝ) (hr : r ≠ 0) (hs : s ≠ 0) :
    Commute (resolvent A hA r hr) (resolvent A hA s hs) := by
  by_cases hrs : r = s
  · subst s
    exact Commute.refl _
  · have hp := resolvent_identity A hA r s hr hs
    have hm := resolvent_identity A hA s r hs hr
    have hc : Complex.I * ((r - s : ℝ) : ℂ) =
        -(Complex.I * ((s - r : ℝ) : ℂ)) := by push_cast; ring
    rw [hc, neg_smul] at hm
    have hh : (Complex.I * ((s - r : ℝ) : ℂ)) •
        (resolvent A hA r hr * resolvent A hA s hs) =
      (Complex.I * ((s - r : ℝ) : ℂ)) •
        (resolvent A hA s hs * resolvent A hA r hr) := by
      rw [← hp, ← neg_inj, ← hm]
      abel
    have hn : Complex.I * ((s - r : ℝ) : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hrs)))
    exact (smul_right_injective _ hn) hh

theorem regularized_commute_resolvent (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (r s : ℝ) (hr : r ≠ 0) (hs : s ≠ 0) :
    Commute (regularized A hA r hr) (resolvent A hA s hs) := by
  unfold regularized
  exact ((resolvent_commute A hA r s hr hs).add_left
    (resolvent_commute A hA (-r) s (neg_ne_zero.mpr hr) hs)).smul_left _

theorem regularized_commute (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (r s : ℝ) (hr : r ≠ 0) (hs : s ≠ 0) :
    Commute (regularized A hA r hr) (regularized A hA s hs) := by
  change Commute (regularized A hA r hr)
    (((s ^ 2 / 2 : ℝ) : ℂ) •
      (resolvent A hA s hs + resolvent A hA (-s) (neg_ne_zero.mpr hs)))
  exact ((regularized_commute_resolvent A hA r s hr hs).add_right
    (regularized_commute_resolvent A hA r (-s) hr (neg_ne_zero.mpr hs))).smul_right _

end RecognitionPhysics.Derivation.Foundation.NativeSelfAdjointCommutation
