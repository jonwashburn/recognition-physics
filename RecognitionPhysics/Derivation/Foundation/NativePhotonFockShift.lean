import RecognitionPhysics.Foundation.NativePhotonSectorOperator
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonFockShift
open LinearPMap
open scoped ENNReal InnerProductSpace Topology
noncomputable section
variable (H : ℕ → Type*) [∀ n, NormedAddCommGroup (H n)]
variable [∀ n, InnerProductSpace ℂ (H n)] [∀ n, CompleteSpace (H n)]
abbrev Carrier := lp H 2
variable {H}

def imageDomain (T : (∀ n, H n) →ₗ[ℂ] (∀ n, H n)) : Submodule ℂ (Carrier H) where
  carrier := {ψ | Memℓp (T ψ) 2}
  zero_mem' := by
    change Memℓp (T ⇑(0 : Carrier H)) 2
    rw [lp.coeFn_zero, _root_.map_zero]
    exact zero_memℓp
  add_mem' := by
    intro ψ φ hψ hφ
    change Memℓp (T ⇑(ψ + φ)) 2
    rw [lp.coeFn_add, _root_.map_add]
    exact Memℓp.add hψ hφ
  smul_mem' := by
    intro c ψ hψ
    change Memℓp (T ⇑(c • ψ)) 2
    rw [lp.coeFn_smul, _root_.map_smul]
    exact Memℓp.const_smul hψ c

def imageApply (T : (∀ n, H n) →ₗ[ℂ] (∀ n, H n)) (ψ : imageDomain T) : Carrier H :=
  ⟨T (ψ : Carrier H), ψ.property⟩

def imageLinear (T : (∀ n, H n) →ₗ[ℂ] (∀ n, H n)) : imageDomain T →ₗ[ℂ] Carrier H where
  toFun := imageApply T
  map_add' := by
    intro ψ φ
    ext n
    simp [imageApply, lp.coeFn_add, _root_.map_add]
  map_smul' := by
    intro c ψ
    ext n
    simp [imageApply, lp.coeFn_smul, _root_.map_smul]

def maximalImage (T : (∀ n, H n) →ₗ[ℂ] (∀ n, H n)) : Carrier H →ₗ.[ℂ] Carrier H :=
  ⟨imageDomain T, imageLinear T⟩

@[simp] theorem maximalImage_apply (T : (∀ n, H n) →ₗ[ℂ] (∀ n, H n))
    (ψ : (maximalImage T).domain) (n : ℕ) : maximalImage T ψ n = T (ψ : Carrier H) n := rfl

theorem maximalImage_dense_of_singles (T : (∀ n, H n) →ₗ[ℂ] (∀ n, H n))
    (hs : ∀ n (v : H n), lp.single 2 n v ∈ (maximalImage T).domain) :
    Dense ((maximalImage T).domain : Set (Carrier H)) := by
  intro ψ
  apply mem_closure_of_tendsto (lp.hasSum_single ENNReal.ofNat_ne_top ψ)
  exact Filter.Eventually.of_forall fun s =>
    (maximalImage T).domain.sum_mem fun n _ => hs n (ψ n)

theorem finiteCore_le_maximalImage (T : (∀ n, H n) →ₗ[ℂ] (∀ n, H n))
    (hs : ∀ n (v : H n), lp.single 2 n v ∈ (maximalImage T).domain) :
    RecognitionPhysics.Foundation.NativePhotonSectorOperator.finiteSectorCore (H := H) ≤ (maximalImage T).domain := by
  apply Submodule.span_le.mpr
  rintro ψ ⟨⟨n, v⟩, rfl⟩
  exact hs n v

theorem le_maximalImage_of_coordinates {A : Carrier H →ₗ.[ℂ] Carrier H}
    (T : (∀ n, H n) →ₗ[ℂ] (∀ n, H n))
    (hA : ∀ ψ : A.domain, ∀ n, A ψ n = T (ψ : Carrier H) n) : A ≤ maximalImage T := by
  have hmem : ∀ ψ : A.domain, (ψ : Carrier H) ∈ imageDomain T := by
    intro ψ
    change Memℓp (T (ψ : Carrier H)) 2
    have heq : T (ψ : Carrier H) = ⇑(A ψ) := funext fun n => (hA ψ n).symm
    rw [heq]
    exact lp.memℓp _
  refine ⟨?_, ?_⟩
  · intro ψ hψ
    exact hmem ⟨ψ, hψ⟩
  · intro ψ φ hψφ
    apply lp.ext
    funext n
    calc
      A ψ n = T (ψ : Carrier H) n := hA ψ n
      _ = T (φ : Carrier H) n := by rw [hψφ]
      _ = maximalImage T φ n := rfl

variable (C : ∀ n, H n →L[ℂ] H (n + 1))

def raiseFamily (ψ : ∀ n, H n) : ∀ n, H n
  | 0 => 0
  | n + 1 => C n (ψ n)

def lowerFamily (ψ : ∀ n, H n) : ∀ n, H n := fun n => (C n).adjoint (ψ (n + 1))

def raiseMap : (∀ n, H n) →ₗ[ℂ] (∀ n, H n) where
  toFun := raiseFamily C
  map_add' := by
    intro ψ φ
    funext n
    cases n <;> simp [raiseFamily]
  map_smul' := by
    intro c ψ
    funext n
    cases n <;> simp [raiseFamily]

def lowerMap : (∀ n, H n) →ₗ[ℂ] (∀ n, H n) where
  toFun := lowerFamily C
  map_add' := by
    intro ψ φ
    funext n
    simp [lowerFamily]
  map_smul' := by
    intro c ψ
    funext n
    simp [lowerFamily]

def raising : Carrier H →ₗ.[ℂ] Carrier H := maximalImage (raiseMap C)
def lowering : Carrier H →ₗ.[ℂ] Carrier H := maximalImage (lowerMap C)

theorem raising_domain (ψ : Carrier H) :
    ψ ∈ (raising C).domain ↔ Memℓp (raiseFamily C ψ) 2 := Iff.rfl

theorem lowering_domain (ψ : Carrier H) :
    ψ ∈ (lowering C).domain ↔ Memℓp (fun n => (C n).adjoint (ψ (n + 1))) 2 := Iff.rfl

@[simp] theorem raising_apply_zero (ψ : (raising C).domain) : raising C ψ 0 = 0 := rfl
@[simp] theorem raising_apply_succ (ψ : (raising C).domain) (n : ℕ) :
    raising C ψ (n + 1) = C n ((ψ : Carrier H) n) := rfl
@[simp] theorem lowering_apply (ψ : (lowering C).domain) (n : ℕ) :
    lowering C ψ n = (C n).adjoint ((ψ : Carrier H) (n + 1)) := rfl

theorem finite_support_mem_raising (ψ : Carrier H) (hψ : Set.Finite {n | ψ n ≠ 0}) :
    ψ ∈ (raising C).domain := by
  change Memℓp (raiseFamily C ψ) 2
  apply (memℓp_zero ?_).of_exponent_ge (zero_le _)
  apply (hψ.image Nat.succ).subset
  intro m hm
  cases m with
  | zero => simp [raiseFamily] at hm
  | succ n =>
      refine ⟨n, ?_, rfl⟩
      change ψ n ≠ 0
      intro hz
      apply hm
      simp [raiseFamily, hz]

theorem finite_support_mem_lowering (ψ : Carrier H) (hψ : Set.Finite {n | ψ n ≠ 0}) :
    ψ ∈ (lowering C).domain := by
  change Memℓp (lowerFamily C ψ) 2
  apply (memℓp_zero ?_).of_exponent_ge (zero_le _)
  have hpre : Set.Finite (Nat.succ ⁻¹' {n | ψ n ≠ 0}) :=
    Set.Finite.preimage Nat.succ_injective.injOn hψ
  apply hpre.subset
  intro n hn
  change ψ (n + 1) ≠ 0
  intro hz
  apply hn
  simp [lowerFamily, hz]

theorem single_support_finite (n : ℕ) (v : H n) : Set.Finite {m | lp.single 2 n v m ≠ 0} := by
  apply (Set.finite_singleton n).subset
  intro m hm
  change m = n
  by_contra hmn
  exact hm (lp.single_apply_ne 2 n v hmn)

theorem single_mem_raising (n : ℕ) (v : H n) : lp.single 2 n v ∈ (raising C).domain :=
  finite_support_mem_raising C _ (single_support_finite n v)
theorem single_mem_lowering (n : ℕ) (v : H n) : lp.single 2 n v ∈ (lowering C).domain :=
  finite_support_mem_lowering C _ (single_support_finite n v)

theorem raising_single (n : ℕ) (v : H n) :
    raising C ⟨lp.single 2 n v, single_mem_raising C n v⟩ = lp.single 2 (n + 1) (C n v) := by
  apply lp.ext
  funext m
  cases m with
  | zero =>
      change 0 = lp.single 2 (n + 1) (C n v) 0
      rw [lp.single_apply_ne 2 (n + 1) (C n v) (Nat.zero_ne_add_one n)]
  | succ m =>
      change C m (lp.single 2 n v m) = lp.single 2 (n + 1) (C n v) (m + 1)
      by_cases hmn : m = n
      · subst m; simp
      · have hsucc : m + 1 ≠ n + 1 := fun h => hmn (Nat.succ.inj h)
        rw [lp.single_apply_ne 2 n v hmn, _root_.map_zero, lp.single_apply_ne 2 (n + 1) (C n v) hsucc]

theorem lowering_single_zero (v : H 0) :
    lowering C ⟨lp.single 2 0 v, single_mem_lowering C 0 v⟩ = 0 := by
  apply lp.ext
  funext n
  change (C n).adjoint (lp.single 2 0 v (n + 1)) = 0
  rw [lp.single_apply_ne 2 0 v (Nat.succ_ne_zero n), _root_.map_zero]

theorem lowering_single_succ (n : ℕ) (v : H (n + 1)) :
    lowering C ⟨lp.single 2 (n + 1) v, single_mem_lowering C (n + 1) v⟩ =
      lp.single 2 n ((C n).adjoint v) := by
  apply lp.ext
  funext m
  change (C m).adjoint (lp.single 2 (n + 1) v (m + 1)) = lp.single 2 n ((C n).adjoint v) m
  by_cases hmn : m = n
  · subst m; simp
  · have hsucc : m + 1 ≠ n + 1 := fun h => hmn (Nat.succ.inj h)
    rw [lp.single_apply_ne 2 (n + 1) v hsucc, _root_.map_zero, lp.single_apply_ne 2 n ((C n).adjoint v) hmn]

theorem finiteCore_le_raising :
    RecognitionPhysics.Foundation.NativePhotonSectorOperator.finiteSectorCore (H := H) ≤ (raising C).domain :=
  finiteCore_le_maximalImage (raiseMap C) (single_mem_raising C)
theorem finiteCore_le_lowering :
    RecognitionPhysics.Foundation.NativePhotonSectorOperator.finiteSectorCore (H := H) ≤ (lowering C).domain :=
  finiteCore_le_maximalImage (lowerMap C) (single_mem_lowering C)
theorem raising_denseDomain : Dense ((raising C).domain : Set (Carrier H)) :=
  maximalImage_dense_of_singles (raiseMap C) (single_mem_raising C)
theorem lowering_denseDomain : Dense ((lowering C).domain : Set (Carrier H)) :=
  maximalImage_dense_of_singles (lowerMap C) (single_mem_lowering C)

theorem raising_isFormalAdjoint_lowering : (raising C).IsFormalAdjoint (lowering C) := by
  intro ψ φ
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  rw [(lp.summable_inner (𝕜 := ℂ) (raising C ψ) (φ : Carrier H)).tsum_eq_zero_add]
  simp only [raising_apply_zero, inner_zero_left, zero_add, raising_apply_succ, lowering_apply]
  exact tsum_congr fun n =>
    ((C n).adjoint_inner_right ((ψ : Carrier H) n) ((φ : Carrier H) (n + 1))).symm

theorem raising_adjoint_apply (ψ : (raising C)†.domain) (n : ℕ) :
    (raising C)† ψ n = (C n).adjoint ((ψ : Carrier H) (n + 1)) := by
  apply ext_inner_right ℂ
  intro v
  have h := (LinearPMap.adjoint_isFormalAdjoint (raising_denseDomain C))
    ψ ⟨lp.single 2 n v, single_mem_raising C n v⟩
  rw [raising_single, lp.inner_single_right, lp.inner_single_right] at h
  exact h.trans ((C n).adjoint_inner_left v ((ψ : Carrier H) (n + 1))).symm

theorem lowering_adjoint_apply_zero (ψ : (lowering C)†.domain) : (lowering C)† ψ 0 = 0 := by
  apply ext_inner_right ℂ
  intro v
  have h := (LinearPMap.adjoint_isFormalAdjoint (lowering_denseDomain C))
    ψ ⟨lp.single 2 0 v, single_mem_lowering C 0 v⟩
  rw [lowering_single_zero, inner_zero_right, lp.inner_single_right] at h
  simpa only [inner_zero_left] using h

theorem lowering_adjoint_apply_succ (ψ : (lowering C)†.domain) (n : ℕ) :
    (lowering C)† ψ (n + 1) = C n ((ψ : Carrier H) n) := by
  apply ext_inner_right ℂ
  intro v
  have h := (LinearPMap.adjoint_isFormalAdjoint (lowering_denseDomain C))
    ψ ⟨lp.single 2 (n + 1) v, single_mem_lowering C (n + 1) v⟩
  rw [lowering_single_succ, lp.inner_single_right, lp.inner_single_right] at h
  exact h.trans ((C n).adjoint_inner_right ((ψ : Carrier H) n) v)

theorem raising_adjoint_eq_lowering : (raising C)† = lowering C := by
  apply le_antisymm
  · exact le_maximalImage_of_coordinates (lowerMap C) (fun ψ n => raising_adjoint_apply C ψ n)
  · exact (raising_isFormalAdjoint_lowering C).le_adjoint (raising_denseDomain C)

theorem lowering_adjoint_eq_raising : (lowering C)† = raising C := by
  apply le_antisymm
  · apply le_maximalImage_of_coordinates (raiseMap C)
    intro ψ n
    cases n with
    | zero => exact lowering_adjoint_apply_zero C ψ
    | succ n => exact lowering_adjoint_apply_succ C ψ n
  · exact (raising_isFormalAdjoint_lowering C).symm.le_adjoint (lowering_denseDomain C)

theorem raising_isClosed : (raising C).IsClosed := by
  rw [← lowering_adjoint_eq_raising C]
  exact LinearPMap.adjoint_isClosed (lowering_denseDomain C)
theorem lowering_isClosed : (lowering C).IsClosed := by
  rw [← raising_adjoint_eq_lowering C]
  exact LinearPMap.adjoint_isClosed (raising_denseDomain C)

end
end RecognitionPhysics.Derivation.Foundation.NativePhotonFockShift
