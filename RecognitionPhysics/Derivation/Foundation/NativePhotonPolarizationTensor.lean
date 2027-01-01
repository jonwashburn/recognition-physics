import RecognitionPhysics.Derivation.Foundation.NativePhotonTransverseSector
import Mathlib.Analysis.Normed.Operator.Bilinear

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonPolarizationTensor

open NativePhotonFreeField NativePhotonTransverseSector NativePhotonDispersion
open scoped BigOperators

noncomputable section

def labelSplit (n : ℕ) : (Fin (n + 1) → Fin 3) ≃
    (Fin 1 → Fin 3) × (Fin n → Fin 3) where
  toFun p := (fun _ => p 0, fun i => p i.succ)
  invFun q := Fin.cons (q.1 0) q.2
  left_inv p := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  right_inv q := by
    apply Prod.ext
    · funext i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      rfl
    · rfl

def tensorValue (n : ℕ) (u : Polarization 1) (v : Polarization n) :
    Polarization (n + 1) :=
  WithLp.toLp 2 (fun p => u (fun _ : Fin 1 => p 0) * v (fun i => p i.succ))

@[simp] theorem tensorValue_apply (n : ℕ) (u : Polarization 1)
    (v : Polarization n) (p : Fin (n + 1) → Fin 3) :
    tensorValue n u v p = u (fun _ : Fin 1 => p 0) * v (fun i => p i.succ) := rfl

theorem tensorValue_norm_sq (n : ℕ) (u : Polarization 1) (v : Polarization n) :
    ‖tensorValue n u v‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  calc
    (∑ p, ‖tensorValue n u v p‖ ^ 2) =
        ∑ q : (Fin 1 → Fin 3) × (Fin n → Fin 3), ‖u q.1‖ ^ 2 * ‖v q.2‖ ^ 2 := by
      apply Fintype.sum_equiv (labelSplit n)
      intro p
      change ‖u (fun _ : Fin 1 => p 0) * v (fun i => p i.succ)‖ ^ 2 = _
      rw [norm_mul, mul_pow]
      rfl
    _ = (∑ p, ‖u p‖ ^ 2) * ∑ q, ‖v q‖ ^ 2 := by
      rw [Fintype.sum_prod_type]
      simp only [← Finset.mul_sum, ← Finset.sum_mul]

theorem tensorValue_norm (n : ℕ) (u : Polarization 1) (v : Polarization n) :
    ‖tensorValue n u v‖ = ‖u‖ * ‖v‖ := by
  have h := tensorValue_norm_sq n u v
  have hn := norm_nonneg (tensorValue n u v)
  have hp := mul_nonneg (norm_nonneg u) (norm_nonneg v)
  nlinarith

def tensorLinear (n : ℕ) : Polarization 1 →ₗ[ℂ]
    Polarization n →ₗ[ℂ] Polarization (n + 1) where
  toFun u :=
    { toFun := tensorValue n u
      map_add' := by
        intro v w
        ext p
        simp only [tensorValue_apply, PiLp.add_apply, mul_add]
      map_smul' := by
        intro c v
        ext p
        simp only [tensorValue_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  map_add' := by
    intro u w
    ext v p
    change tensorValue n (u + w) v p = tensorValue n u v p + tensorValue n w v p
    simp only [tensorValue_apply, PiLp.add_apply, add_mul]
  map_smul' := by
    intro c u
    ext v p
    change tensorValue n (c • u) v p = c * tensorValue n u v p
    simp only [tensorValue_apply, PiLp.smul_apply, smul_eq_mul]
    ring

def polarizationInsert (n : ℕ) : Polarization 1 →L[ℂ]
    Polarization n →L[ℂ] Polarization (n + 1) :=
  (tensorLinear n).mkContinuous₂ 1 (fun u v => by
    change ‖tensorValue n u v‖ ≤ 1 * ‖u‖ * ‖v‖
    rw [tensorValue_norm, one_mul])

@[simp] theorem polarizationInsert_apply (n : ℕ) (u : Polarization 1)
    (v : Polarization n) (p : Fin (n + 1) → Fin 3) :
    polarizationInsert n u v p =
      u (fun _ : Fin 1 => p 0) * v (fun i => p i.succ) := rfl

theorem polarizationInsert_norm (n : ℕ) (u : Polarization 1) (v : Polarization n) :
    ‖polarizationInsert n u v‖ = ‖u‖ * ‖v‖ := tensorValue_norm n u v

end
end RecognitionPhysics.Derivation.Foundation.NativePhotonPolarizationTensor
