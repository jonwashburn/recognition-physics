import RecognitionPhysics.Derivation.ConstantsOfNature.NativeNestedImageFubini

noncomputable section
namespace RecognitionPhysics.Derivation.ConstantsOfNature.NativeCompactLpFlattening
open RecognitionPhysics.Quantum.HilbertFiberOperators NativeNestedImageFubini

section General
variable {I J E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def flattenValue (v : FiberSpace I (FiberSpace J E)) : FiberSpace (I × J) E :=
  ⟨fun p => v p.1 p.2,
    (memlp_nested_iff (fun i j => v i j) (fun i => lp.memℓp (v i))).mp
      (lp.memℓp v)⟩

def nestValue (v : FiberSpace (I × J) E) : FiberSpace I (FiberSpace J E) :=
  ⟨fun i => ⟨fun j => v (i,j), memlp_row _ (lp.memℓp v) i⟩,
    (memlp_nested_iff (fun i j => v (i,j))
      (fun i => memlp_row _ (lp.memℓp v) i)).mpr (lp.memℓp v)⟩

theorem flattenValue_norm (v : FiberSpace I (FiberSpace J E)) :
    ‖flattenValue v‖ = ‖v‖ := by
  have hsq : ‖flattenValue v‖ ^ 2 = ‖v‖ ^ 2 := by
    calc
      ‖flattenValue v‖ ^ 2 = ∑' p : I × J, ‖v p.1 p.2‖ ^ 2 :=
        norm_sq_eq_tsum (flattenValue v)
      _ = ∑' i : I, ∑' j : J, ‖v i j‖ ^ 2 :=
        (summable_norm_sq (flattenValue v)).tsum_prod
      _ = ∑' i : I, ‖v i‖ ^ 2 :=
        tsum_congr (fun i => (norm_sq_eq_tsum (v i)).symm)
      _ = ‖v‖ ^ 2 := (norm_sq_eq_tsum v).symm
  nlinarith [norm_nonneg (flattenValue v), norm_nonneg v]

def flatten : FiberSpace I (FiberSpace J E) ≃ₗᵢ[ℂ] FiberSpace (I × J) E where
  toFun := flattenValue
  invFun := nestValue
  left_inv v := by
    apply lp.ext
    funext i
    apply lp.ext
    funext j
    rfl
  right_inv v := by
    apply lp.ext
    funext p
    rfl
  map_add' v w := by
    apply lp.ext
    funext p
    rfl
  map_smul' c v := by
    apply lp.ext
    funext p
    rfl
  norm_map' := flattenValue_norm

@[simp] theorem flatten_apply (v : FiberSpace I (FiberSpace J E)) (i : I) (j : J) :
    flatten v (i,j) = v i j := rfl

@[simp] theorem flatten_symm_apply (v : FiberSpace (I × J) E) (i : I) (j : J) :
    flatten.symm v i j = v (i,j) := rfl
end General

end RecognitionPhysics.Derivation.ConstantsOfNature.NativeCompactLpFlattening
