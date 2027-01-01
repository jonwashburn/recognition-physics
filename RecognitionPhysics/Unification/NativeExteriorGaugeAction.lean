import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.CliffordAlgebra.Grading
import Mathlib.Algebra.Module.Submodule.Equiv

namespace RecognitionPhysics.Unification.NativeExteriorGaugeAction

universe u v w

variable {H : Type u} {K : Type v} {L : Type w}
variable [AddCommGroup H] [Module ℂ H]
variable [AddCommGroup K] [Module ℂ K]
variable [AddCommGroup L] [Module ℂ L]

def exteriorEquiv (e : H ≃ₗ[ℂ] K) : ExteriorAlgebra ℂ H ≃ₐ[ℂ] ExteriorAlgebra ℂ K :=
  AlgEquiv.ofAlgHom (ExteriorAlgebra.map e.toLinearMap)
    (ExteriorAlgebra.map e.symm.toLinearMap)
    (by
      apply ExteriorAlgebra.hom_ext
      ext x
      simp)
    (by
      apply ExteriorAlgebra.hom_ext
      ext x
      simp)

@[simp]
theorem exteriorEquiv_apply (e : H ≃ₗ[ℂ] K) (x : ExteriorAlgebra ℂ H) :
    exteriorEquiv e x = ExteriorAlgebra.map e.toLinearMap x := rfl

@[simp]
theorem exteriorEquiv_ι (e : H ≃ₗ[ℂ] K) (v : H) :
    exteriorEquiv e (ExteriorAlgebra.ι ℂ v) = ExteriorAlgebra.ι ℂ (e v) := by
  simp

theorem exteriorEquiv_wedge (e : H ≃ₗ[ℂ] K) (x y : ExteriorAlgebra ℂ H) :
    exteriorEquiv e (x * y) = exteriorEquiv e x * exteriorEquiv e y :=
  map_mul (exteriorEquiv e) x y

@[simp]
theorem exteriorEquiv_ιMulti (e : H ≃ₗ[ℂ] K) {n : ℕ} (v : Fin n → H) :
    exteriorEquiv e (ExteriorAlgebra.ιMulti ℂ n v) =
      ExteriorAlgebra.ιMulti ℂ n (e ∘ v) := by
  exact ExteriorAlgebra.map_apply_ιMulti e.toLinearMap v

theorem exteriorEquiv_trans (e : H ≃ₗ[ℂ] K) (f : K ≃ₗ[ℂ] L) :
    exteriorEquiv (e.trans f) = (exteriorEquiv e).trans (exteriorEquiv f) := by
  apply AlgEquiv.coe_algHom_injective
  apply ExteriorAlgebra.hom_ext
  ext x
  simp

@[simp]
theorem exteriorEquiv_refl :
    exteriorEquiv (LinearEquiv.refl ℂ H) = AlgEquiv.refl := by
  apply AlgEquiv.coe_algHom_injective
  apply ExteriorAlgebra.hom_ext
  ext x
  simp

theorem exteriorEquiv_symm (e : H ≃ₗ[ℂ] K) :
    exteriorEquiv e.symm = (exteriorEquiv e).symm := by
  rfl

def exteriorAction : (H ≃ₗ[ℂ] H) →* (ExteriorAlgebra ℂ H ≃ₐ[ℂ] ExteriorAlgebra ℂ H) where
  toFun := exteriorEquiv
  map_one' := exteriorEquiv_refl
  map_mul' e f := exteriorEquiv_trans f e

@[simp]
theorem exteriorAction_ι (e : H ≃ₗ[ℂ] H) (v : H) :
    exteriorAction e (ExteriorAlgebra.ι ℂ v) = ExteriorAlgebra.ι ℂ (e v) :=
  exteriorEquiv_ι e v

theorem exteriorAction_injective : Function.Injective (exteriorAction (H := H)) := by
  intro e f h
  apply LinearEquiv.ext
  intro v
  apply (ExteriorAlgebra.ι_inj ℂ _ _).mp
  have hv := congrArg (fun a => a (ExteriorAlgebra.ι ℂ v)) h
  simpa only [exteriorAction_ι] using hv

def inducedAction {G : Type*} [Group G] (ρ : G →* (H ≃ₗ[ℂ] H)) :
    G →* (ExteriorAlgebra ℂ H ≃ₐ[ℂ] ExteriorAlgebra ℂ H) :=
  exteriorAction.comp ρ

@[simp]
theorem inducedAction_ι {G : Type*} [Group G]
    (ρ : G →* (H ≃ₗ[ℂ] H)) (g : G) (v : H) :
    inducedAction ρ g (ExteriorAlgebra.ι ℂ v) = ExteriorAlgebra.ι ℂ (ρ g v) :=
  exteriorAction_ι (ρ g) v

theorem inducedAction_wedge {G : Type*} [Group G]
    (ρ : G →* (H ≃ₗ[ℂ] H)) (g : G) (x y : ExteriorAlgebra ℂ H) :
    inducedAction ρ g (x * y) = inducedAction ρ g x * inducedAction ρ g y :=
  map_mul (inducedAction ρ g) x y

theorem inducedAction_comp {G : Type*} [Group G]
    (ρ : G →* (H ≃ₗ[ℂ] H)) (g h : G) (x : ExteriorAlgebra ℂ H) :
    inducedAction ρ (g * h) x = inducedAction ρ g (inducedAction ρ h x) := by
  rw [map_mul]
  rfl

abbrev paritySpace (H : Type u) [AddCommGroup H] [Module ℂ H] (p : ZMod 2) :=
  CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ H) p

theorem generator_range_map (e : H ≃ₗ[ℂ] K) :
    (LinearMap.range (ExteriorAlgebra.ι ℂ (M := H))).map
        (ExteriorAlgebra.map e.toLinearMap).toLinearMap =
      LinearMap.range (ExteriorAlgebra.ι ℂ (M := K)) := by
  have he : LinearMap.range e.toLinearMap = ⊤ :=
    LinearMap.range_eq_top.mpr e.surjective
  rw [ExteriorAlgebra.ι_range_map_map, he, Submodule.map_top]

theorem paritySpace_map (e : H ≃ₗ[ℂ] K) (p : ZMod 2) :
    (paritySpace H p).map (ExteriorAlgebra.map e.toLinearMap).toLinearMap =
      paritySpace K p := by
  simp_rw [paritySpace, CliffordAlgebra.evenOdd, Submodule.map_iSup,
    Submodule.map_pow]
  change (⨆ j : { n : ℕ // (n : ZMod 2) = p },
    ((LinearMap.range (ExteriorAlgebra.ι ℂ (M := H))).map
      (ExteriorAlgebra.map e.toLinearMap).toLinearMap) ^ (j : ℕ)) = _
  rw [generator_range_map]

def parityEquiv (e : H ≃ₗ[ℂ] K) (p : ZMod 2) :
    paritySpace H p ≃ₗ[ℂ] paritySpace K p :=
  (exteriorEquiv e).toLinearEquiv.ofSubmodules _ _ (paritySpace_map e p)

@[simp]
theorem parityEquiv_coe (e : H ≃ₗ[ℂ] K) (p : ZMod 2) (x : paritySpace H p) :
    (parityEquiv e p x : ExteriorAlgebra ℂ K) = exteriorEquiv e x := rfl

def parityAction (p : ZMod 2) :
    (H ≃ₗ[ℂ] H) →* (paritySpace H p ≃ₗ[ℂ] paritySpace H p) where
  toFun e := parityEquiv e p
  map_one' := by
    apply LinearEquiv.ext
    intro x
    apply Subtype.ext
    change exteriorEquiv (1 : H ≃ₗ[ℂ] H) x = x
    have h := congrArg (fun a => a (x : ExteriorAlgebra ℂ H))
      (exteriorAction (H := H)).map_one
    exact h
  map_mul' e f := by
    apply LinearEquiv.ext
    intro x
    apply Subtype.ext
    change exteriorEquiv (e * f) x = exteriorEquiv e (exteriorEquiv f x)
    have h := congrArg (fun a => a (x : ExteriorAlgebra ℂ H))
      ((exteriorAction (H := H)).map_mul e f)
    exact h

end RecognitionPhysics.Unification.NativeExteriorGaugeAction
