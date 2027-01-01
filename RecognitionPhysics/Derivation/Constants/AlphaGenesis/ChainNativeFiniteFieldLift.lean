import Mathlib.Analysis.Normed.Lp.PiLp

noncomputable section
namespace RecognitionPhysics.Derivation.Constants.AlphaGenesis.ChainNativeFiniteFieldLift

abbrev Coordinates (ι E : Type*) := PiLp 2 (fun _ : ι => E)

def assemble {ι E : Type*} (v : ι → E) : Coordinates ι E := WithLp.toLp 2 v

@[simp] theorem assemble_apply {ι E : Type*} (v : ι → E) (i : ι) :
    assemble v i = v i := rfl

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℂ E]

private def coordinateMap (L : ι → E →L[ℂ] E) : Coordinates ι E →L[ℂ] (ι → E) :=
  ContinuousLinearMap.pi fun i : ι =>
    (L i).comp (PiLp.proj (𝕜 := ℂ) 2 (fun _ : ι => E) i)

private def reassemble : (ι → E) →L[ℂ] Coordinates ι E :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι => E)).symm.toContinuousLinearMap

def fieldLift (L : ι → E →L[ℂ] E) : Coordinates ι E →L[ℂ] Coordinates ι E :=
  reassemble.comp (coordinateMap L)

@[simp] theorem fieldLift_apply (L : ι → E →L[ℂ] E) (v : Coordinates ι E) (i : ι) :
    fieldLift L v i = L i (v i) := rfl

def isometryLift (U : E ≃ₗᵢ[ℂ] E) : Coordinates ι E →L[ℂ] Coordinates ι E :=
  (LinearIsometryEquiv.piLpCongrRight 2 (fun _ : ι => U)).toContinuousLinearEquiv.toContinuousLinearMap

@[simp] theorem isometryLift_apply (U : E ≃ₗᵢ[ℂ] E) (v : Coordinates ι E) (i : ι) :
    isometryLift U v i = U (v i) := rfl

theorem isometryLift_eq_fieldLift (U : E ≃ₗᵢ[ℂ] E) :
    isometryLift (ι := ι) U =
      fieldLift (fun _ : ι => U.toContinuousLinearEquiv.toContinuousLinearMap) := by
  apply ContinuousLinearMap.ext
  intro v
  apply PiLp.ext
  intro i
  rfl

end RecognitionPhysics.Derivation.Constants.AlphaGenesis.ChainNativeFiniteFieldLift
