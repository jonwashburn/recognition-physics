import RecognitionPhysics.Foundation.NativeSelfAdjointResolvent
import Mathlib.Analysis.InnerProductSpace.l2Space

noncomputable section
namespace RecognitionPhysics.Derivation.ConstantsOfNature.NativeAtomicInjectedResolvent

open LinearPMap Foundation
open RecognitionPhysics.Foundation.NativeSelfAdjointResolvent
open scoped InnerProductSpace ENNReal

section GeneralSpatial
variable {ι E : Type*} [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

abbrev Whole := lp (fun _ : ι => E) 2

variable (A : Whole (ι := ι) (E := E) →ₗ.[ℂ] Whole (ι := ι) (E := E))
    (hA : IsSelfAdjoint A) (ρ : ℝ) (hρ : ρ ≠ 0) (r : ι)

def responseDomain (v : E) : A.domain :=
  inverseDomain A hA ρ hρ (lp.single 2 r v)

def response : E →L[ℂ] Whole (ι := ι) (E := E) :=
  (resolvent A hA ρ hρ).comp
    (lp.singleContinuousLinearMap ℂ (fun _ : ι => E) 2 r)

theorem responseDomain_coe (v : E) :
    (responseDomain A hA ρ hρ r v : Whole) = response A hA ρ hρ r v := rfl

theorem response_mem_domain (v : E) :
    response A hA ρ hρ r v ∈ A.domain :=
  (responseDomain A hA ρ hρ r v).property

theorem response_source (v : E) :
    A (responseDomain A hA ρ hρ r v) +
      (Complex.I * (ρ : ℂ)) • response A hA ρ hρ r v = lp.single 2 r v :=
  shift_resolvent A hA ρ hρ (lp.single 2 r v)

theorem response_bound (v : E) :
    ‖response A hA ρ hρ r v‖ ≤ |ρ|⁻¹ * ‖v‖ := by
  have hb := resolvent_bound A hA ρ hρ (lp.single 2 r v)
  simpa only [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)] using hb

theorem response_unique (v : E) (u : A.domain)
    (hu : A u + (Complex.I * (ρ : ℂ)) • (u : Whole) = lp.single 2 r v) :
    u = responseDomain A hA ρ hρ r v := by
  apply shift_injective A hA ρ hρ
  exact hu.trans (response_source A hA ρ hρ r v).symm

theorem response_coefficient (v : E) (t : ι) :
    A (responseDomain A hA ρ hρ r v) t +
      (Complex.I * (ρ : ℂ)) • (response A hA ρ hρ r v) t =
      (lp.single (E := fun _ : ι => E) 2 r v) t := by
  exact congrArg (fun ψ : Whole => ψ t) (response_source A hA ρ hρ r v)

def siteGreen (v : E) : E := response A hA ρ hρ r v r

def spatialTail (v : E) : Whole (ι := ι) (E := E) :=
  response A hA ρ hρ r v - lp.single 2 r (siteGreen A hA ρ hρ r v)

theorem response_split (v : E) :
    response A hA ρ hρ r v =
      lp.single 2 r (siteGreen A hA ρ hρ r v) + spatialTail A hA ρ hρ r v := by
  unfold spatialTail
  abel

theorem spatialTail_at_injection (v : E) :
    spatialTail A hA ρ hρ r v r = 0 := by
  simp [spatialTail, siteGreen]

theorem response_with_tail_residual (v : E) :
    A (responseDomain A hA ρ hρ r v) +
      (Complex.I * (ρ : ℂ)) •
        (lp.single 2 r (siteGreen A hA ρ hρ r v) +
          spatialTail A hA ρ hρ r v) = lp.single 2 r v := by
  rw [← response_split]
  exact response_source A hA ρ hρ r v

end GeneralSpatial

end RecognitionPhysics.Derivation.ConstantsOfNature.NativeAtomicInjectedResolvent
