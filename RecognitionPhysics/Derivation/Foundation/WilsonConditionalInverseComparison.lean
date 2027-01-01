import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic

namespace RecognitionPhysics.Derivation.Foundation.WilsonConditionalInverseComparison
open scoped InnerProductSpace BigOperators
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

 def quadratic (A : E →ₗ[ℝ] E) (v : E) : ℝ := ⟪v,A v⟫_ℝ
 def StrictPositive (A : E →ₗ[ℝ] E) : Prop := ∀ v, v ≠ 0 → 0 < quadratic A v

omit [FiniteDimensional ℝ E] in
theorem quadratic_nonneg (A : E →ₗ[ℝ] E) (hA : StrictPositive A) (v : E) :
    0 ≤ quadratic A v := by
  by_cases hv : v=0
  · simp [quadratic,hv]
  · exact (hA v hv).le

omit [FiniteDimensional ℝ E] in
theorem positive_injective (A : E →ₗ[ℝ] E) (hA : StrictPositive A) : Function.Injective A := by
  intro v w hvw
  apply sub_eq_zero.mp
  by_contra h
  have hp := hA (v-w) h
  have hz : A (v-w)=0 := by rw [map_sub,hvw,sub_self]
  simp [quadratic,hz] at hp

def inverse (A : E →ₗ[ℝ] E) (hA : StrictPositive A) : E ≃ₗ[ℝ] E :=
  (LinearEquiv.ofInjectiveEndo A (positive_injective A hA)).symm

theorem inverse_equation (A : E →ₗ[ℝ] E) (hA : StrictPositive A) (x : E) :
    A (inverse A hA x)=x :=
  (LinearEquiv.ofInjectiveEndo A (positive_injective A hA)).apply_symm_apply x

theorem inverse_unique (A : E →ₗ[ℝ] E) (hA : StrictPositive A) (x y : E) (hy : A y=x) :
    y=inverse A hA x :=
  positive_injective A hA (hy.trans (inverse_equation A hA x).symm)

omit [FiniteDimensional ℝ E] in
theorem quadratic_smul (A : E →ₗ[ℝ] E) (c : ℝ) (x : E) :
    quadratic A (c • x)=c^2*quadratic A x := by
  simp only [quadratic,map_smul,inner_smul_left,inner_smul_right,conj_trivial]
  ring

theorem variational_identity (A : E →ₗ[ℝ] E) (hA : StrictPositive A)
    (hsym : A.IsSymmetric) (x z : E) :
    2*⟪x,z⟫_ℝ-quadratic A z =
      ⟪x,inverse A hA x⟫_ℝ-quadratic A (z-inverse A hA x) := by
  have hy := inverse_equation A hA x
  have hc : ⟪inverse A hA x,A z⟫_ℝ=⟪x,z⟫_ℝ := by
    rw [← hsym,hy]
  simp only [quadratic,map_sub,inner_sub_left,inner_sub_right,hy,hc,
    real_inner_comm z x,real_inner_comm (inverse A hA x) x]
  ring

theorem variational_upper (A : E →ₗ[ℝ] E) (hA : StrictPositive A)
    (hsym : A.IsSymmetric) (x z : E) :
    2*⟪x,z⟫_ℝ-quadratic A z ≤ ⟪x,inverse A hA x⟫_ℝ := by
  rw [variational_identity A hA hsym]
  exact sub_le_self _ (quadratic_nonneg A hA _)

theorem variational_attained (A : E →ₗ[ℝ] E) (hA : StrictPositive A) (x : E) :
    2*⟪x,inverse A hA x⟫_ℝ-quadratic A (inverse A hA x)=⟪x,inverse A hA x⟫_ℝ := by
  rw [quadratic,inverse_equation,real_inner_comm (inverse A hA x) x]
  ring

theorem inverse_order (A B : E →ₗ[ℝ] E) (hA : StrictPositive A) (hB : StrictPositive B)
    (hAsym : A.IsSymmetric) (hAB : ∀ v,quadratic A v ≤ quadratic B v) (x : E) :
    ⟪x,inverse B hB x⟫_ℝ ≤ ⟪x,inverse A hA x⟫_ℝ := by
  rw [← variational_attained B hB x]
  exact (sub_le_sub_left (hAB (inverse B hB x)) _).trans
    (variational_upper A hA hAsym x _)

theorem inverse_lower_scaled (A B : E →ₗ[ℝ] E) (hA : StrictPositive A) (hB : StrictPositive B)
    (hBsym : B.IsSymmetric) (c : ℝ) (hc : 0 < c)
    (hBA : ∀ v,quadratic B v ≤ c*quadratic A v) (x : E) :
    c⁻¹*⟪x,inverse A hA x⟫_ℝ ≤ ⟪x,inverse B hB x⟫_ℝ := by
  have hv := variational_upper B hB hBsym x (c⁻¹ • inverse A hA x)
  have hb := hBA (c⁻¹ • inverse A hA x)
  rw [quadratic_smul A] at hb
  have hqa : quadratic A (inverse A hA x)=⟪x,inverse A hA x⟫_ℝ := by
    rw [quadratic,inverse_equation,real_inner_comm]
  rw [hqa] at hb
  rw [inner_smul_right] at hv
  have he : c*(c⁻¹^2*⟪x,inverse A hA x⟫_ℝ)=c⁻¹*⟪x,inverse A hA x⟫_ℝ := by
    field_simp [hc.ne']
  rw [he] at hb
  linarith

theorem low_precision_scalar (t : ℝ) (ht : 0 ≤ t) (ha : t ≤ 1/50) :
    0 < 1-2*t ∧ t/(1-2*t) ≤ (25/24 : ℝ)*t := by
  have hd : 0 < 1-2*t := by linarith
  refine ⟨hd,(div_le_iff₀ hd).mpr ?_⟩
  have hh := mul_nonneg ht (show 0 ≤ 1/50-t by linarith)
  nlinarith

theorem low_precision_diagonal {ι : Type*} [Fintype ι] (t x : ι → ℝ)
    (ht : ∀ i,0 ≤ t i) (ha : ∀ i,t i ≤ 1/50) :
    (∑ i,t i/(1-2*t i)*(x i)^2) ≤ (25/24 : ℝ)*(∑ i,t i*(x i)^2) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
    (low_precision_scalar (t i) (ht i) (ha i)).2 (sq_nonneg (x i))

omit [FiniteDimensional ℝ E] in

theorem diagonal_strict_positive {ι : Type*} [Fintype ι]
    (A : E →ₗ[ℝ] E) (coordinates : E →ₗ[ℝ] (ι → ℝ))
    (hinj : Function.Injective coordinates) (t : ι → ℝ) (ht : ∀ i,0 < t i)
    (hdiag : ∀ v,quadratic A v=∑ i,t i*(coordinates v i)^2) : StrictPositive A := by
  intro v hv
  have he : ∃ i,coordinates v i ≠ 0 := by
    by_contra! hh
    apply hv
    apply hinj
    ext i
    simp only [hh,map_zero,Pi.zero_apply]
  obtain ⟨i,hi⟩ := he
  rw [hdiag]
  exact Finset.sum_pos' (fun j _ => mul_nonneg (ht j).le (sq_nonneg _))
    ⟨i,Finset.mem_univ i,mul_pos (ht i) (sq_pos_of_ne_zero hi)⟩

theorem conditional_inverse_comparison {ι : Type*} [Fintype ι]
    (A B : E →ₗ[ℝ] E) (hA : StrictPositive A)
    (hAsym : A.IsSymmetric) (hBsym : B.IsSymmetric)
    (coordinates : E → ι → ℝ) (t : ι → ℝ)
    (ht : ∀ i,0 ≤ t i) (ha : ∀ i,t i ≤ 1/50)
    (hdiag : ∀ v,quadratic A v=∑ i,t i*(coordinates v i)^2)
    (hlower : ∀ v,quadratic A v ≤ quadratic B v)
    (hupper : ∀ v,quadratic B v ≤ ∑ i,t i/(1-2*t i)*(coordinates v i)^2) (x : E) :
    let hB : StrictPositive B := fun v hv => (hA v hv).trans_le (hlower v)
    (24/25 : ℝ)*⟪x,inverse A hA x⟫_ℝ ≤ ⟪x,inverse B hB x⟫_ℝ ∧
      ⟪x,inverse B hB x⟫_ℝ ≤ ⟪x,inverse A hA x⟫_ℝ := by
  intro hB
  refine ⟨?_,inverse_order A B hA hB hAsym hlower x⟩
  have hBA (v : E) : quadratic B v ≤ (25/24 : ℝ)*quadratic A v := by
    rw [hdiag]
    exact (hupper v).trans (low_precision_diagonal t (coordinates v) ht ha)
  have h := inverse_lower_scaled A B hA hB hBsym (25/24) (by norm_num) hBA x
  norm_num at h ⊢
  exact h

end
end RecognitionPhysics.Derivation.Foundation.WilsonConditionalInverseComparison
