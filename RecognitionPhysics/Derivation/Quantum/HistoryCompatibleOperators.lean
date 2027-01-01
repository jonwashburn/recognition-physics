import RecognitionPhysics.Derivation.Quantum.HistoryInductiveLimit
import Mathlib.Algebra.Star.Subalgebra
import Mathlib.Algebra.Algebra.Pi

namespace RecognitionPhysics.Derivation.Quantum.HistoryCompatibleOperators

noncomputable section

open HistoryInductiveLimit
open scoped InnerProductSpace

variable (H : ℕ → Type*) [∀ n, NormedAddCommGroup (H n)]
  [∀ n, InnerProductSpace ℂ (H n)] [∀ n, CompleteSpace (H n)]
  (V : ∀ n, H n →ₗᵢ[ℂ] H (n + 1))

abbrev Families := ∀ n, H n →L[ℂ] H n

def UniformlyBounded (A : Families H) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖A n‖ ≤ C

def Compatible (A : Families H) : Prop :=
  ∀ n (x : H n), A (n + 1) (V n x) = V n (A n x)

theorem compatible_scalar (c : ℂ) :
    Compatible H V (algebraMap ℂ (Families H) c) := by
  intro n x
  change c • V n x = V n (c • x)
  exact ((V n).map_smul c x).symm

theorem compatible_add {A B : Families H}
    (hA : Compatible H V A) (hB : Compatible H V B) :
    Compatible H V (A + B) := by
  intro n x
  change A (n + 1) (V n x) + B (n + 1) (V n x) = V n (A n x + B n x)
  rw [hA, hB, map_add]

theorem compatible_mul {A B : Families H}
    (hA : Compatible H V A) (hB : Compatible H V B) :
    Compatible H V (A * B) := by
  intro n x
  change A (n + 1) (B (n + 1) (V n x)) = V n (A n (B n x))
  rw [hB, hA]

theorem uniformlyBounded_scalar (c : ℂ) :
    UniformlyBounded H (algebraMap ℂ (Families H) c) := by
  refine ⟨‖c‖, norm_nonneg c, fun n => ?_⟩
  change ‖algebraMap ℂ (H n →L[ℂ] H n) c‖ ≤ ‖c‖
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg c)
  intro x
  change ‖c • x‖ ≤ ‖c‖ * ‖x‖
  exact le_of_eq (norm_smul c x)

theorem uniformlyBounded_add {A B : Families H}
    (hA : UniformlyBounded H A) (hB : UniformlyBounded H B) :
    UniformlyBounded H (A + B) := by
  obtain ⟨C, hC, hA⟩ := hA
  obtain ⟨D, hD, hB⟩ := hB
  refine ⟨C + D, add_nonneg hC hD, fun n => ?_⟩
  exact (norm_add_le (A n) (B n)).trans (add_le_add (hA n) (hB n))

theorem uniformlyBounded_mul {A B : Families H}
    (hA : UniformlyBounded H A) (hB : UniformlyBounded H B) :
    UniformlyBounded H (A * B) := by
  obtain ⟨C, hC, hA⟩ := hA
  obtain ⟨D, hD, hB⟩ := hB
  refine ⟨C * D, mul_nonneg hC hD, fun n => ?_⟩
  exact (norm_mul_le (A n) (B n)).trans
    (mul_le_mul (hA n) (hB n) (norm_nonneg (B n)) hC)

theorem uniformlyBounded_star {A : Families H}
    (hA : UniformlyBounded H A) : UniformlyBounded H (star A) := by
  obtain ⟨C, hC, hA⟩ := hA
  refine ⟨C, hC, fun n => ?_⟩
  change ‖(A n).adjoint‖ ≤ C
  rw [LinearIsometryEquiv.norm_map]
  exact hA n

def operatorAlgebra : StarSubalgebra ℂ (Families H) where
  carrier := {A | UniformlyBounded H A ∧ Compatible H V A ∧ Compatible H V (star A)}
  zero_mem' := by
    change UniformlyBounded H 0 ∧ Compatible H V 0 ∧ Compatible H V (star 0)
    have h := uniformlyBounded_scalar H (0 : ℂ)
    have hc := compatible_scalar H V (0 : ℂ)
    simpa only [map_zero, star_zero] using And.intro h (And.intro hc hc)
  one_mem' := by
    change UniformlyBounded H 1 ∧ Compatible H V 1 ∧ Compatible H V (star 1)
    have h := uniformlyBounded_scalar H (1 : ℂ)
    have hc := compatible_scalar H V (1 : ℂ)
    simpa only [map_one, star_one] using And.intro h (And.intro hc hc)
  add_mem' := by
    intro A B hA hB
    refine ⟨uniformlyBounded_add H hA.1 hB.1,
      compatible_add H V hA.2.1 hB.2.1, ?_⟩
    simpa only [star_add] using compatible_add H V hA.2.2 hB.2.2
  mul_mem' := by
    intro A B hA hB
    refine ⟨uniformlyBounded_mul H hA.1 hB.1,
      compatible_mul H V hA.2.1 hB.2.1, ?_⟩
    simpa only [star_mul] using compatible_mul H V hB.2.2 hA.2.2
  algebraMap_mem' c := by
    refine ⟨uniformlyBounded_scalar H c, compatible_scalar H V c, ?_⟩
    simpa only [← algebraMap_star_comm] using compatible_scalar H V (star c)
  star_mem' := by
    intro A hA
    refine ⟨uniformlyBounded_star H hA.1, hA.2.2, ?_⟩
    simpa only [star_star] using hA.2.1

theorem extension_exists (A : operatorAlgebra H V) :
    ∃! U : Carrier H V →L[ℂ] Carrier H V,
      ∀ n (x : H n), U (stage H V n x) = stage H V n (A.val n x) := by
  obtain ⟨C, hC, hbound⟩ := A.property.1
  obtain ⟨U, hU, _, huniq⟩ := HilbertTowerExtension.boundedExtension
    (fun n m h => (advance H V h : H n →ₗᵢ[ℂ] H m).toLinearMap)
    (stage H V) (fun _ _ h x => stage_advance H V h x) (stage_dense H V)
    (fun n => (stage H V n).toContinuousLinearMap.comp (A.val n))
    (fun _ _ h x => advance_cocone H V
      (fun n y => stage H V n (A.val n y))
      (fun n y => by
        change stage H V (n + 1) (A.val (n + 1) (V n y)) =
          stage H V n (A.val n y)
        rw [A.property.2.1 n y, stage_compatible]) h x)
    C hC (fun n x => by
      change ‖stage H V n (A.val n x)‖ ≤ C * ‖x‖
      rw [(stage H V n).norm_map]
      exact ((A.val n).le_opNorm x).trans
        (mul_le_mul_of_nonneg_right (hbound n) (norm_nonneg x)))
  exact ⟨U, hU, fun W hW => huniq W hW⟩

def extend (A : operatorAlgebra H V) : Carrier H V →L[ℂ] Carrier H V :=
  Classical.choose (extension_exists H V A)

@[simp] theorem extend_stage (A : operatorAlgebra H V) (n : ℕ) (x : H n) :
    extend H V A (stage H V n x) = stage H V n (A.val n x) :=
  (Classical.choose_spec (extension_exists H V A)).1 n x

theorem stage_ext {S T : Carrier H V →L[ℂ] Carrier H V}
    (h : ∀ n (x : H n), S (stage H V n x) = T (stage H V n x)) : S = T := by
  apply ContinuousLinearMap.coeFn_injective
  apply (stage_dense H V).equalizer S.continuous T.continuous
  funext z
  exact h z.1 z.2

theorem extend_adjoint_pair (A : operatorAlgebra H V) (x y : Carrier H V) :
    inner ℂ (extend H V A x) y = inner ℂ x (extend H V (star A) y) := by
  refine (stage_dense H V).induction_on₂ (p := fun x y =>
    inner ℂ (extend H V A x) y = inner ℂ x (extend H V (star A) y)) ?_ ?_ x y
  · exact isClosed_eq
      (((extend H V A).continuous.comp continuous_fst).inner continuous_snd)
      (continuous_fst.inner ((extend H V (star A)).continuous.comp continuous_snd))
  · rintro ⟨n, a⟩ ⟨m, b⟩
    rw [← stage_advance H V (Nat.le_max_left n m) a,
      ← stage_advance H V (Nat.le_max_right n m) b,
      extend_stage, extend_stage,
      (stage H V (max n m)).inner_map_map,
      (stage H V (max n m)).inner_map_map]
    exact ((A.val (max n m)).adjoint_inner_right _ _).symm

theorem extend_star (A : operatorAlgebra H V) :
    extend H V (star A) = star (extend H V A) := by
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  change inner ℂ x (extend H V (star A) y) =
    inner ℂ x ((extend H V A).adjoint y)
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact (extend_adjoint_pair H V A x y).symm

def representation : operatorAlgebra H V →⋆ₐ[ℂ] (Carrier H V →L[ℂ] Carrier H V) where
  toFun := extend H V
  map_zero' := by
    apply stage_ext H V
    intro n x
    rw [extend_stage]
    exact (stage H V n).map_zero
  map_one' := by
    apply stage_ext H V
    intro n x
    rw [extend_stage]
    rfl
  map_add' A B := by
    apply stage_ext H V
    intro n x
    rw [extend_stage]
    change stage H V n (A.val n x + B.val n x) =
      extend H V A (stage H V n x) + extend H V B (stage H V n x)
    rw [map_add, extend_stage, extend_stage]
  map_mul' A B := by
    apply stage_ext H V
    intro n x
    rw [extend_stage]
    change stage H V n (A.val n (B.val n x)) =
      extend H V A (extend H V B (stage H V n x))
    rw [extend_stage, extend_stage]
  commutes' c := by
    apply stage_ext H V
    intro n x
    rw [extend_stage]
    change stage H V n (c • x) = c • stage H V n x
    exact (stage H V n).map_smul c x
  map_star' := extend_star H V

theorem representation_injective : Function.Injective (representation H V) := by
  intro A B h
  apply Subtype.ext
  funext n
  apply ContinuousLinearMap.ext
  intro x
  apply (stage H V n).injective
  rw [← extend_stage H V A, ← extend_stage H V B]
  exact congrArg (fun U : Carrier H V →L[ℂ] Carrier H V => U (stage H V n x)) h

theorem stage_operator_norm_le (A : operatorAlgebra H V) (n : ℕ) :
    ‖A.val n‖ ≤ ‖representation H V A‖ := by
  apply ContinuousLinearMap.opNorm_le_bound (A.val n)
    (norm_nonneg (representation H V A))
  intro x
  have h := (extend H V A).le_opNorm (stage H V n x)
  rw [extend_stage, (stage H V n).norm_map, (stage H V n).norm_map] at h
  exact h

theorem representation_norm_le (A : operatorAlgebra H V) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ n, ‖A.val n‖ ≤ C) : ‖representation H V A‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro x
  refine (stage_dense H V).induction_on
    (p := fun y => ‖extend H V A y‖ ≤ C * ‖y‖) x ?_ ?_
  · exact isClosed_le (extend H V A).continuous.norm (continuous_const.mul continuous_norm)
  · rintro ⟨n, y⟩
    rw [extend_stage, (stage H V n).norm_map, (stage H V n).norm_map]
    exact ((A.val n).le_opNorm y).trans
      (mul_le_mul_of_nonneg_right (hbound n) (norm_nonneg y))

theorem representation_norm_le_iff (A : operatorAlgebra H V) (C : ℝ) (hC : 0 ≤ C) :
    ‖representation H V A‖ ≤ C ↔ ∀ n, ‖A.val n‖ ≤ C := by
  exact ⟨fun h n => (stage_operator_norm_le H V A n).trans h,
    representation_norm_le H V A C hC⟩

end
end RecognitionPhysics.Derivation.Quantum.HistoryCompatibleOperators
