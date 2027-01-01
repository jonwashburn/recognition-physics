import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Adjoint

namespace RecognitionPhysics.Quantum.HilbertFiberOperators

noncomputable section

section Bounded

variable {ι : Type*} {E F G : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℂ E]
variable [NormedAddCommGroup F] [NormedSpace ℂ F]
variable [NormedAddCommGroup G] [NormedSpace ℂ G]

abbrev FiberSpace (ι : Type*) (E : Type*) [NormedAddCommGroup E] :=
  lp (fun _ : ι => E) 2

theorem summable_norm_sq (v : FiberSpace ι E) :
    Summable (fun i => ‖v i‖ ^ 2) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    (lp.memℓp v).summable (by norm_num : 0 < (2 : ENNReal).toReal)

theorem norm_sq_eq_tsum (v : FiberSpace ι E) :
    ‖v‖ ^ 2 = ∑' i, ‖v i‖ ^ 2 := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ENNReal).toReal) v

theorem fiber_norm_sq_le (T : E →L[ℂ] F) (x : E) :
    ‖T x‖ ^ 2 ≤ ‖T‖ ^ 2 * ‖x‖ ^ 2 := by
  have h := (sq_le_sq₀ (norm_nonneg (T x))
    (mul_nonneg (norm_nonneg T) (norm_nonneg x))).2 (T.le_opNorm x)
  simpa only [mul_pow] using h

theorem summable_image_norm_sq (T : E →L[ℂ] F) (v : FiberSpace ι E) :
    Summable (fun i => ‖T (v i)‖ ^ 2) := by
  exact Summable.of_nonneg_of_le (fun i => sq_nonneg _)
    (fun i => fiber_norm_sq_le T (v i))
    ((summable_norm_sq v).mul_left (‖T‖ ^ 2))

def liftValue (T : E →L[ℂ] F) (v : FiberSpace ι E) : FiberSpace ι F :=
  ⟨fun i => T (v i), memℓp_gen (by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      summable_image_norm_sq T v)⟩

theorem liftValue_apply (T : E →L[ℂ] F) (v : FiberSpace ι E) (i : ι) :
    liftValue T v i = T (v i) := rfl

theorem liftValue_norm_le (T : E →L[ℂ] F) (v : FiberSpace ι E) :
    ‖liftValue T v‖ ≤ ‖T‖ * ‖v‖ := by
  apply (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))).1
  rw [norm_sq_eq_tsum]
  calc
    (∑' i, ‖liftValue T v i‖ ^ 2) ≤ ∑' i, ‖T‖ ^ 2 * ‖v i‖ ^ 2 :=
      Summable.tsum_le_tsum (fun i => fiber_norm_sq_le T (v i))
        (summable_image_norm_sq T v) ((summable_norm_sq v).mul_left _)
    _ = ‖T‖ ^ 2 * ∑' i, ‖v i‖ ^ 2 := tsum_mul_left
    _ = (‖T‖ * ‖v‖) ^ 2 := by rw [← norm_sq_eq_tsum, mul_pow]

def liftLinear (T : E →L[ℂ] F) : FiberSpace ι E →ₗ[ℂ] FiberSpace ι F where
  toFun := liftValue T
  map_add' v w := by
    apply lp.ext
    funext i
    exact T.map_add (v i) (w i)
  map_smul' c v := by
    apply lp.ext
    funext i
    exact T.map_smul c (v i)

def lift (T : E →L[ℂ] F) : FiberSpace ι E →L[ℂ] FiberSpace ι F :=
  (liftLinear T).mkContinuous ‖T‖ (liftValue_norm_le T)

theorem lift_apply (T : E →L[ℂ] F) (v : FiberSpace ι E) (i : ι) :
    lift T v i = T (v i) := rfl

theorem lift_norm_le (T : E →L[ℂ] F) : ‖lift (ι := ι) T‖ ≤ ‖T‖ :=
  (lift T).opNorm_le_bound (norm_nonneg _) (liftValue_norm_le T)

theorem lift_zero : lift (ι := ι) (0 : E →L[ℂ] F) = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  apply lp.ext
  funext i
  rfl

theorem lift_id : lift (ι := ι) (ContinuousLinearMap.id ℂ E) =
    ContinuousLinearMap.id ℂ (FiberSpace ι E) := by
  apply ContinuousLinearMap.ext
  intro v
  apply lp.ext
  funext i
  rfl

theorem lift_add (S T : E →L[ℂ] F) :
    lift (ι := ι) (S + T) = lift S + lift T := by
  apply ContinuousLinearMap.ext
  intro v
  apply lp.ext
  funext i
  rfl

theorem lift_smul (c : ℂ) (T : E →L[ℂ] F) :
    lift (ι := ι) (c • T) = c • lift T := by
  apply ContinuousLinearMap.ext
  intro v
  apply lp.ext
  funext i
  rfl

theorem lift_comp (S : F →L[ℂ] G) (T : E →L[ℂ] F) :
    lift (ι := ι) (S.comp T) = (lift S).comp (lift T) := by
  apply ContinuousLinearMap.ext
  intro v
  apply lp.ext
  funext i
  rfl

theorem lift_norm [Nonempty ι] (T : E →L[ℂ] F) :
    ‖lift (ι := ι) T‖ = ‖T‖ := by
  classical
  apply le_antisymm (lift_norm_le T)
  obtain ⟨i⟩ := ‹Nonempty ι›
  apply T.opNorm_le_bound (norm_nonneg _)
  intro x
  let v : FiberSpace ι E := lp.single 2 i x
  have heval : lift T v i = T x := by
    change T ((lp.single 2 i x : FiberSpace ι E) i) = T x
    rw [lp.single_apply_self]
  calc
    ‖T x‖ = ‖lift T v i‖ := congrArg norm heval.symm
    _ ≤ ‖lift T v‖ := lp.norm_apply_le_norm (by norm_num) _ i
    _ ≤ ‖lift (ι := ι) T‖ * ‖v‖ := (lift T).le_opNorm v
    _ = ‖lift (ι := ι) T‖ * ‖x‖ := by
      rw [lp.norm_single (by norm_num : (0 : ENNReal) < 2)]

theorem lift_injective [Nonempty ι] :
    Function.Injective (lift (ι := ι) : (E →L[ℂ] F) → _) := by
  classical
  intro S T h
  obtain ⟨i⟩ := ‹Nonempty ι›
  apply ContinuousLinearMap.ext
  intro x
  have heval := congrArg (fun L : FiberSpace ι E →L[ℂ] FiberSpace ι F =>
    L (lp.single 2 i x) i) h
  simpa only [lift_apply, lp.single_apply_self] using heval

theorem nested_lift_norm_le {κ : Type*} (T : E →L[ℂ] F) :
    ‖lift (ι := κ) (lift (ι := ι) T)‖ ≤ ‖T‖ :=
  (lift_norm_le (lift T)).trans (lift_norm_le T)

end Bounded

section Adjoint

variable {ι E F : Type*}
variable [NormedAddCommGroup E] [NormedAddCommGroup F]
variable [InnerProductSpace ℂ E] [InnerProductSpace ℂ F]
variable [CompleteSpace E] [CompleteSpace F]

theorem lift_adjoint (T : E →L[ℂ] F) :
    lift (ι := ι) (ContinuousLinearMap.adjoint T) =
      ContinuousLinearMap.adjoint (lift (ι := ι) T) := by
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).2
  intro v w
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  apply tsum_congr
  intro i
  exact ContinuousLinearMap.adjoint_inner_left T (w i) (v i)

end Adjoint

section FiniteProduct

open scoped BigOperators

variable {ι S H K L : Type*}
variable [Fintype S] [Fintype H] [Fintype K] [Fintype L]

def productSlice (v : EuclideanSpace ℂ (S × H)) (s : S) : EuclideanSpace ℂ H :=
  WithLp.toLp 2 (fun h => v (s, h))

theorem productSlice_apply (v : EuclideanSpace ℂ (S × H)) (s : S) (h : H) :
    productSlice v s h = v (s, h) := rfl

theorem product_norm_sq (v : EuclideanSpace ℂ (S × H)) :
    ‖v‖ ^ 2 = ∑ s : S, ‖productSlice v s‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro s _
  exact (EuclideanSpace.norm_sq_eq (productSlice v s)).symm

theorem product_inner (v w : EuclideanSpace ℂ (S × H)) :
    inner ℂ v w = ∑ s : S, inner ℂ (productSlice v s) (productSlice w s) := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro s _
  exact (PiLp.inner_apply (productSlice v s) (productSlice w s)).symm

def productValue (T : EuclideanSpace ℂ H →L[ℂ] EuclideanSpace ℂ K)
    (v : EuclideanSpace ℂ (S × H)) : EuclideanSpace ℂ (S × K) :=
  WithLp.toLp 2 (fun q => T (productSlice v q.1) q.2)

theorem productValue_apply (T : EuclideanSpace ℂ H →L[ℂ] EuclideanSpace ℂ K)
    (v : EuclideanSpace ℂ (S × H)) (s : S) (k : K) :
    productValue T v (s, k) = T (productSlice v s) k := rfl

theorem productSlice_productValue
    (T : EuclideanSpace ℂ H →L[ℂ] EuclideanSpace ℂ K)
    (v : EuclideanSpace ℂ (S × H)) (s : S) :
    productSlice (productValue T v) s = T (productSlice v s) := by
  apply WithLp.ofLp_injective 2
  funext k
  rfl

theorem productValue_norm_le
    (T : EuclideanSpace ℂ H →L[ℂ] EuclideanSpace ℂ K)
    (v : EuclideanSpace ℂ (S × H)) : ‖productValue T v‖ ≤ ‖T‖ * ‖v‖ := by
  apply (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))).1
  rw [product_norm_sq]
  calc
    (∑ s, ‖productSlice (productValue T v) s‖ ^ 2) =
        ∑ s, ‖T (productSlice v s)‖ ^ 2 := by
      simp only [productSlice_productValue]
    _ ≤ ∑ s, ‖T‖ ^ 2 * ‖productSlice v s‖ ^ 2 :=
      Finset.sum_le_sum (fun s _ => fiber_norm_sq_le T _)
    _ = ‖T‖ ^ 2 * ∑ s, ‖productSlice v s‖ ^ 2 := (Finset.mul_sum ..).symm
    _ = (‖T‖ * ‖v‖) ^ 2 := by rw [← product_norm_sq, mul_pow]

def productLinear (T : EuclideanSpace ℂ H →L[ℂ] EuclideanSpace ℂ K) :
    EuclideanSpace ℂ (S × H) →ₗ[ℂ] EuclideanSpace ℂ (S × K) where
  toFun := productValue T
  map_add' v w := by
    apply WithLp.ofLp_injective 2
    funext q
    change T (productSlice v q.1 + productSlice w q.1) q.2 = _
    rw [T.map_add]
    rfl
  map_smul' c v := by
    apply WithLp.ofLp_injective 2
    funext q
    change T (c • productSlice v q.1) q.2 = _
    rw [T.map_smul]
    rfl

set_option maxHeartbeats 800000 in

def productLift (T : EuclideanSpace ℂ H →L[ℂ] EuclideanSpace ℂ K) :
    EuclideanSpace ℂ (S × H) →L[ℂ] EuclideanSpace ℂ (S × K) :=
  (productLinear (S := S) T).mkContinuous ‖T‖ (productValue_norm_le (S := S) T)

theorem productLift_apply (T : EuclideanSpace ℂ H →L[ℂ] EuclideanSpace ℂ K)
    (v : EuclideanSpace ℂ (S × H)) (s : S) (k : K) :
    productLift T v (s, k) = T (productSlice v s) k := rfl

set_option maxHeartbeats 800000 in
theorem productLift_norm_le (T : EuclideanSpace ℂ H →L[ℂ] EuclideanSpace ℂ K) :
    ‖productLift (S := S) T‖ ≤ ‖T‖ :=
  (productLift (S := S) T).opNorm_le_bound (norm_nonneg _)
    (productValue_norm_le (S := S) T)

theorem productLift_id : productLift (S := S) (ContinuousLinearMap.id ℂ
    (EuclideanSpace ℂ H)) = ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (S × H)) := by
  apply ContinuousLinearMap.ext
  intro v
  apply WithLp.ofLp_injective 2
  funext q
  rfl

theorem productLift_add (T U : EuclideanSpace ℂ H →L[ℂ] EuclideanSpace ℂ K) :
    productLift (S := S) (T + U) = productLift T + productLift U := by
  apply ContinuousLinearMap.ext
  intro v
  apply WithLp.ofLp_injective 2
  funext q
  rfl

theorem productLift_smul (c : ℂ) (T : EuclideanSpace ℂ H →L[ℂ] EuclideanSpace ℂ K) :
    productLift (S := S) (c • T) = c • productLift T := by
  apply ContinuousLinearMap.ext
  intro v
  apply WithLp.ofLp_injective 2
  funext q
  rfl

theorem productLift_comp (U : EuclideanSpace ℂ K →L[ℂ] EuclideanSpace ℂ L)
    (T : EuclideanSpace ℂ H →L[ℂ] EuclideanSpace ℂ K) :
    productLift (S := S) (U.comp T) = (productLift U).comp (productLift T) := by
  apply ContinuousLinearMap.ext
  intro v
  apply WithLp.ofLp_injective 2
  funext q
  change U (T (productSlice v q.1)) q.2 =
    U (productSlice (productValue T v) q.1) q.2
  rw [productSlice_productValue]

theorem productLift_adjoint (T : EuclideanSpace ℂ H →L[ℂ] EuclideanSpace ℂ K) :
    productLift (S := S) (ContinuousLinearMap.adjoint T) =
      ContinuousLinearMap.adjoint (productLift (S := S) T) := by
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).2
  intro v w
  rw [product_inner, product_inner]
  apply Finset.sum_congr rfl
  intro s _
  change inner ℂ (productSlice (productValue (ContinuousLinearMap.adjoint T) v) s)
    (productSlice w s) = inner ℂ (productSlice v s)
      (productSlice (productValue T w) s)
  rw [productSlice_productValue, productSlice_productValue]
  exact ContinuousLinearMap.adjoint_inner_left T (productSlice w s) (productSlice v s)

theorem productLift_injective [Nonempty S] :
    Function.Injective (productLift (S := S) :
      (EuclideanSpace ℂ H →L[ℂ] EuclideanSpace ℂ K) → _) := by
  intro T U heq
  obtain ⟨s⟩ := ‹Nonempty S›
  apply ContinuousLinearMap.ext
  intro x
  let v : EuclideanSpace ℂ (S × H) := WithLp.toLp 2 (fun q => x q.2)
  have hs : productSlice v s = x := by
    apply WithLp.ofLp_injective 2
    funext h
    rfl
  apply WithLp.ofLp_injective 2
  funext k
  have h := congrArg (fun Q : EuclideanSpace ℂ (S × H) →L[ℂ]
    EuclideanSpace ℂ (S × K) => Q v (s, k)) heq
  simpa only [productLift_apply, hs] using h

theorem lift_productLift_norm_le
    (T : EuclideanSpace ℂ H →L[ℂ] EuclideanSpace ℂ K) :
    ‖lift (ι := ι) (productLift (S := S) T)‖ ≤ ‖T‖ :=
  (lift_norm_le _).trans (productLift_norm_le T)

end FiniteProduct

end

end RecognitionPhysics.Quantum.HilbertFiberOperators
