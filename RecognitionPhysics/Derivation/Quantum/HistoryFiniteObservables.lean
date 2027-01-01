import RecognitionPhysics.Derivation.Quantum.HistoryInductiveLimit

namespace RecognitionPhysics.Derivation.Quantum.HistoryInductiveLimit
noncomputable section
open scoped InnerProductSpace

variable (H : ℕ → Type*) [∀ n, NormedAddCommGroup (H n)]
  [∀ n, InnerProductSpace ℂ (H n)] [∀ n, CompleteSpace (H n)]
  (V : ∀ n, H n →ₗᵢ[ℂ] H (n + 1))

def corner (n : ℕ) (A : H n →L[ℂ] H n) : Carrier H V →L[ℂ] Carrier H V :=
  (stage H V n).toContinuousLinearMap.comp (A.comp (backward (stage H V n)))

@[simp] theorem corner_apply_stage (n : ℕ) (A : H n →L[ℂ] H n) (x : H n) :
    corner H V n A (stage H V n x) = stage H V n (A x) := by
  change stage H V n (A (backward (stage H V n) (stage H V n x))) = _
  rw [backward_forward]

theorem corner_injective (n : ℕ) : Function.Injective (corner H V n) := by
  intro A B h
  apply ContinuousLinearMap.ext
  intro x
  apply (stage H V n).injective
  have hx := congrArg (fun T : Carrier H V →L[ℂ] Carrier H V => T (stage H V n x)) h
  simpa only [corner_apply_stage] using hx

@[simp] theorem corner_add (n : ℕ) (A B : H n →L[ℂ] H n) :
    corner H V n (A + B) = corner H V n A + corner H V n B := by
  apply ContinuousLinearMap.ext
  intro x
  change stage H V n (A (backward (stage H V n) x) + B (backward (stage H V n) x)) = _
  exact (stage H V n).map_add _ _

@[simp] theorem corner_mul (n : ℕ) (A B : H n →L[ℂ] H n) :
    corner H V n (A * B) = corner H V n A * corner H V n B := by
  apply ContinuousLinearMap.ext
  intro x
  change stage H V n (A (B (backward (stage H V n) x))) =
    stage H V n (A (backward (stage H V n)
      (stage H V n (B (backward (stage H V n) x)))))
  rw [backward_forward]

@[simp] theorem corner_adjoint (n : ℕ) (A : H n →L[ℂ] H n) :
    (corner H V n A).adjoint = corner H V n A.adjoint := by
  simp only [corner, backward, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.comp_assoc]

def stageProjection (n : ℕ) : Carrier H V →L[ℂ] Carrier H V :=
  corner H V n (ContinuousLinearMap.id ℂ (H n))

@[simp] theorem stageProjection_idempotent (n : ℕ) :
    stageProjection H V n * stageProjection H V n = stageProjection H V n := by
  rw [stageProjection, ← corner_mul]
  rfl

theorem stage_backward {n m : ℕ} (h : n ≤ m) (x : H n) :
    backward (stage H V m) (stage H V n x) = advance H V h x := by
  rw [← stage_advance H V h x, backward_forward]

theorem corner_matrix_element {n m : ℕ} (h : n ≤ m) (A : H m →L[ℂ] H m)
    (x y : H n) :
    inner ℂ (stage H V n x) (corner H V m A (stage H V n y)) =
      inner ℂ (advance H V h x) (A (advance H V h y)) := by
  rw [← stage_advance H V h x, ← stage_advance H V h y, corner_apply_stage,
    (stage H V m).inner_map_map]

end
end RecognitionPhysics.Derivation.Quantum.HistoryInductiveLimit
