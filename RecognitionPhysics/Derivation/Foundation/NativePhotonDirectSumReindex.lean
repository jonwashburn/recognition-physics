import RecognitionPhysics.Derivation.Foundation.NativePhotonUnboundedDirectSum

noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
namespace RecognitionPhysics.Derivation.Foundation.NativePhotonDirectSumReindex

open NativePhotonUnboundedDirectSum
open scoped ENNReal

variable {ι κ E : Type*} [DecidableEq ι] [DecidableEq κ]
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem mem_comp_iff (e : ι ≃ κ) (f : κ → E) :
    Memℓp (fun i => f (e i)) 2 ↔ Memℓp f 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal),
    memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  exact e.summable_iff (f := fun j => ‖f j‖ ^ (2 : ℝ≥0∞).toReal)

def reindex (e : ι ≃ κ) : Carrier κ E ≃ₗᵢ[ℂ] Carrier ι E where
  toFun ψ := ⟨fun i => ψ (e i), (mem_comp_iff e _).mpr (lp.memℓp ψ)⟩
  invFun ψ := ⟨fun j => ψ (e.symm j), (mem_comp_iff e.symm _).mpr (lp.memℓp ψ)⟩
  left_inv ψ := by apply lp.ext; funext j; exact congrArg ψ (e.apply_symm_apply j)
  right_inv ψ := by apply lp.ext; funext i; exact congrArg ψ (e.symm_apply_apply i)
  map_add' ψ φ := by apply lp.ext; rfl
  map_smul' c ψ := by apply lp.ext; rfl
  norm_map' ψ := by
    rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal),
      lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
    change (∑' i, ‖ψ (e i)‖ ^ (2 : ℝ≥0∞).toReal) ^ (1 / (2 : ℝ≥0∞).toReal) =
      (∑' j, ‖ψ j‖ ^ (2 : ℝ≥0∞).toReal) ^ (1 / (2 : ℝ≥0∞).toReal)
    rw [e.tsum_eq (fun j => ‖ψ j‖ ^ (2 : ℝ≥0∞).toReal)]

theorem reindex_apply (e : ι ≃ κ) (ψ : Carrier κ E) (i : ι) :
    reindex e ψ i = ψ (e i) := rfl

theorem domain_iff (e : ι ≃ κ) (A : κ → E →ₗ.[ℂ] E) (ψ : Carrier κ E) :
    reindex e ψ ∈ (operator (fun i => A (e i))).domain ↔
      ψ ∈ (operator A).domain := by
  constructor
  · rintro ⟨hp, hs⟩
    have hq (j : κ) : ψ j ∈ (A j).domain := by
      simpa only [reindex_apply, e.apply_symm_apply] using hp (e.symm j)
    refine ⟨hq, ?_⟩
    apply (mem_comp_iff e (fun j => A j ⟨ψ j, hq j⟩)).mp
    exact hs
  · rintro ⟨hp, hs⟩
    refine ⟨fun i => hp (e i), ?_⟩
    exact (mem_comp_iff e (fun j => A j ⟨ψ j, hp j⟩)).mpr hs

theorem operator_reindex (e : ι ≃ κ) (A : κ → E →ₗ.[ℂ] E)
    (ψ : (operator A).domain) :
    operator (fun i => A (e i))
        ⟨reindex e (ψ : Carrier κ E), (domain_iff e A _).mpr ψ.property⟩ =
      reindex e (operator A ψ) := by
  apply lp.ext
  funext i
  rfl

end RecognitionPhysics.Derivation.Foundation.NativePhotonDirectSumReindex
