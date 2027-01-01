import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Abel

noncomputable section
namespace RecognitionPhysics.Derivation.Constants.AlphaGenesis.ChainNativeWeylAlgebra
open scoped BigOperators

theorem linear_inverse_frame {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (W V : E →L[ℂ] E) (hVW : ∀ x, V (W x) = x)
    (A B D : E) (c : ℂ) (h : c • D = A - W B) :
    V A - c • V D = B := by
  calc
    V A - c • V D = V A - V (c • D) := by rw [map_smul]
    _ = V A - V (A - W B) := by rw [h]
    _ = V A - (V A - V (W B)) := by rw [map_sub]
    _ = V (W B) := sub_sub_self _ _
    _ = B := hVW B

theorem linear_weighted_sum_phase {ι E : Type*}
    [Fintype ι] [AddCommGroup E] [Module ℂ E]
    (L : E →ₗ[ℂ] E) (c : ℂ) (a : ι → ℂ) (u v : ι → E)
    (h : ∀ i, L (u i) = c • v i) :
    L (∑ i, a i • u i) = c • ∑ i, a i • v i := by
  rw [map_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, h i, smul_smul, smul_smul, mul_comm]

theorem diagonal_matrix_phase {ι E : Type*}
    [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℂ E]
    (V M : PiLp 2 (fun _ : ι => E) → PiLp 2 (fun _ : ι => E))
    (L : E →ₗ[ℂ] E) (K : ι → ι → ℂ) (c : ℂ)
    (u v : PiLp 2 (fun _ : ι => E))
    (hV : ∀ x i, V x i = L (x i))
    (hM : ∀ x i, M x i = ∑ j, K i j • x j)
    (hphase : ∀ j, L (u j) = c • v j) :
    V (M u) = c • M v := by
  apply PiLp.ext
  intro i
  rw [hV, hM, PiLp.smul_apply, hM]
  exact linear_weighted_sum_phase L c (K i)
    (fun j => u j) (fun j => v j) hphase

theorem linear_hopping_transport {ι E : Type*}
    [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℂ E]
    (c : ℂ) (U V : E →L[ℂ] E) (A B : ι → E →L[ℂ] E)
    (s r : ι → ℂ) (x : E)
    (hA : ∀ i, V (A i (U x)) = s i • A i x)
    (hB : ∀ i, V (B i (U x)) = r i • B i x) :
    V ((c • (∑ i : ι, (A i + B i))) (U x)) =
      (c • (∑ i : ι, (A i + B i))) x +
        (c • (∑ i : ι, ((s i - 1) • A i + (r i - 1) • B i))) x := by
  simp only [ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sum_apply, ContinuousLinearMap.add_apply,
    map_smul, map_sum, map_add]
  simp_rw [hA, hB]
  rw [← smul_add, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [sub_smul, one_smul]
  abel

theorem inverse_sum_difference {ι E : Type*}
    [Fintype ι] [AddCommGroup E] [Module ℂ E]
    (U : E ≃ₗ[ℂ] E) (c : ℂ) (u v w : ι → E) (d : E)
    (hu : ∀ i, u i = U (v i))
    (hd : d = c • ∑ i, (v i - w i)) :
    U.symm (c • ∑ i, u i) = c • ∑ i, w i + d := by
  rw [hd, map_smul, map_sum]
  simp_rw [hu, U.symm_apply_apply]
  rw [Finset.sum_sub_distrib, smul_sub]
  abel

end RecognitionPhysics.Derivation.Constants.AlphaGenesis.ChainNativeWeylAlgebra
