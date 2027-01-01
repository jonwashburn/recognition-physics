import RecognitionPhysics.Derivation.Quantum.HistoryInductiveLimit
import Mathlib.Logic.Relation
import Mathlib.Topology.Algebra.StarSubalgebra

namespace RecognitionPhysics.Derivation.Quantum.HistoryEventAlgebra

noncomputable section
open scoped InnerProductSpace
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

def rank (u v : K) : K →L[ℂ] K :=
  (ContinuousLinearMap.toSpanSingleton ℂ u).comp (innerSL ℂ v)

@[simp] theorem rank_apply (u v x : K) : rank u v x = inner ℂ v x • u := rfl

theorem rank_mul (u v w z : K) :
    rank u v * rank w z = inner ℂ v w • rank u z := by
  apply ContinuousLinearMap.ext
  intro x
  simp [rank, inner_smul_right, smul_smul, mul_comm]

theorem rank_star (u v : K) : star (rank u v) = rank v u := by
  change (rank u v).adjoint = rank v u
  simp [rank, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_toSpanSingleton, ContinuousLinearMap.adjoint_innerSL_apply]

variable {I : Type*} (v : I → K)

def Connected (i j : I) : Prop :=
  Relation.ReflTransGen (fun a b => inner ℂ (v a) (v b) ≠ 0) i j

def transitions : Set (K →L[ℂ] K) :=
  {A | ∃ i j, Connected v i j ∧ A = rank (v i) (v j)}

def pathSpan : Submodule ℂ (K →L[ℂ] K) :=
  Submodule.span ℂ (insert 1 (transitions v))

theorem rank_mem_pathSpan {i j : I} (h : Connected v i j) :
    rank (v i) (v j) ∈ pathSpan v :=
  Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i,j,h,rfl⟩)

theorem pathSpan_one : (1 : K →L[ℂ] K) ∈ pathSpan v :=
  Submodule.subset_span (Set.mem_insert _ _)

theorem generators_mul_mem (A B : K →L[ℂ] K)
    (hA : A ∈ insert 1 (transitions v)) (hB : B ∈ insert 1 (transitions v)) :
    A * B ∈ pathSpan v := by
  rcases hA with rfl | ⟨i,j,hij,rfl⟩
  · simpa using (Submodule.subset_span hB : B ∈ pathSpan v)
  rcases hB with rfl | ⟨k,l,hkl,rfl⟩
  · simpa using rank_mem_pathSpan v hij
  rw [rank_mul]
  by_cases h : inner ℂ (v j) (v k) = 0
  · simp [h]
  · exact (pathSpan v).smul_mem _ (rank_mem_pathSpan v (hij.trans ((Relation.ReflTransGen.single h).trans hkl)))

theorem pathSpan_mul_mem {A B : K →L[ℂ] K}
    (hA : A ∈ pathSpan v) (hB : B ∈ pathSpan v) : A * B ∈ pathSpan v := by
  apply Submodule.span_induction₂ (p := fun A B _ _ => A * B ∈ pathSpan v)
    (fun A B hA hB => generators_mul_mem v A B hA hB)
    (fun B _ => by simpa using (pathSpan v).zero_mem)
    (fun A _ => by simpa using (pathSpan v).zero_mem)
    (fun A B C _ _ _ hAC hBC => by simpa [add_mul] using (pathSpan v).add_mem hAC hBC)
    (fun A B C _ _ _ hAB hAC => by simpa [mul_add] using (pathSpan v).add_mem hAB hAC)
    (fun c A B _ _ h => by simpa [smul_mul_assoc] using (pathSpan v).smul_mem c h)
    (fun c A B _ _ h => by simpa [mul_smul_comm] using (pathSpan v).smul_mem c h) hA hB

def pathAlgebra : Subalgebra ℂ (K →L[ℂ] K) where
  carrier := pathSpan v
  zero_mem' := (pathSpan v).zero_mem
  add_mem' := (pathSpan v).add_mem
  one_mem' := pathSpan_one v
  mul_mem' := pathSpan_mul_mem v
  algebraMap_mem' c := by
    simpa [Algebra.algebraMap_eq_smul_one] using (pathSpan v).smul_mem c (pathSpan_one v)

def eventAlgebra : Subalgebra ℂ (K →L[ℂ] K) :=
  Algebra.adjoin ℂ (Set.range (fun i => rank (v i) (v i)))

theorem rank_mem_of_edge (S : Subalgebra ℂ (K →L[ℂ] K))
    (hP : ∀ i, rank (v i) (v i) ∈ S) {i j : I}
    (hij : inner ℂ (v i) (v j) ≠ 0) : rank (v i) (v j) ∈ S := by
  have h := S.mul_mem (hP i) (hP j)
  rw [rank_mul] at h
  simpa [smul_smul, hij] using S.smul_mem h (inner ℂ (v i) (v j))⁻¹

theorem rank_mem_of_connected (hv : ∀ i, inner ℂ (v i) (v i) = 1)
    (S : Subalgebra ℂ (K →L[ℂ] K)) (hP : ∀ i, rank (v i) (v i) ∈ S)
    {i j : I} (hij : Connected v i j) : rank (v i) (v j) ∈ S := by
  induction hij using Relation.ReflTransGen.trans_induction_on with
  | refl i => exact hP i
  | single h => exact rank_mem_of_edge v S hP h
  | @trans i j k hij hjk ihij ihjk =>
      have h := S.mul_mem ihij ihjk
      rw [rank_mul, hv j, one_smul] at h
      exact h

theorem eventAlgebra_eq_pathAlgebra (hv : ∀ i, inner ℂ (v i) (v i) = 1) :
    eventAlgebra v = pathAlgebra v := by
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro _ ⟨i,rfl⟩
    exact rank_mem_pathSpan v Relation.ReflTransGen.refl
  · intro A hA
    change A ∈ Submodule.span ℂ (insert 1 (transitions v)) at hA
    apply (Submodule.span_le.mpr ?_ : pathSpan v ≤ (eventAlgebra v).toSubmodule) hA
    rintro B (rfl | ⟨i,j,hij,rfl⟩)
    · exact (eventAlgebra v).one_mem
    · apply rank_mem_of_connected v hv (eventAlgebra v)
      · intro i
        exact Algebra.subset_adjoin ⟨i,rfl⟩
      · exact hij

def eventStarAlgebra : StarSubalgebra ℂ (K →L[ℂ] K) :=
  StarAlgebra.adjoin ℂ (Set.range (fun i => rank (v i) (v i)))

theorem eventStarAlgebra_toSubalgebra :
    (eventStarAlgebra v).toSubalgebra = eventAlgebra v := by
  have hs : star (Set.range (fun i => rank (v i) (v i))) =
      Set.range (fun i => rank (v i) (v i)) := by
    ext A
    change (∃ i, rank (v i) (v i) = star A) ↔ ∃ i, rank (v i) (v i) = A
    constructor <;> rintro ⟨i,h⟩ <;>
      exact ⟨i, by simpa only [rank_star, star_star] using congrArg star h⟩
  unfold eventStarAlgebra
  rw [StarAlgebra.adjoin_toSubalgebra, hs, Set.union_self]
  rfl

def eventNormAlgebra : StarSubalgebra ℂ (K →L[ℂ] K) :=
  (eventStarAlgebra v).topologicalClosure

theorem eventNormAlgebra_eq_pathClosure (hv : ∀ i, inner ℂ (v i) (v i) = 1) :
    (eventNormAlgebra v).toSubalgebra = (pathAlgebra v).topologicalClosure := by
  unfold eventNormAlgebra
  rw [StarSubalgebra.topologicalClosure_toSubalgebra_comm,
    eventStarAlgebra_toSubalgebra, eventAlgebra_eq_pathAlgebra v hv]

theorem eventNormAlgebra_isClosed :
    IsClosed (eventNormAlgebra v : Set (K →L[ℂ] K)) :=
  StarSubalgebra.isClosed_topologicalClosure _

end
end RecognitionPhysics.Derivation.Quantum.HistoryEventAlgebra
