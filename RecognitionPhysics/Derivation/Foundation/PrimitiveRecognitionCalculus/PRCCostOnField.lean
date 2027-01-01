import RecognitionPhysics.Derivation.Cost
import RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus.PRCExpLogField

namespace RecognitionPhysics.Derivation
namespace Foundation
namespace PrimitiveRecognitionCalculus
namespace CostOnField

open ExpLogField

theorem jcost_mem_T {x : ℝ} (hx : x ∈ T) : Cost.Jcost x ∈ T := by
  have h2 : (2 : ℝ) ∈ T := by exact_mod_cast natCast_mem T 2
  unfold Cost.Jcost
  exact sub_mem (div_mem (add_mem hx (inv_mem hx)) h2) (one_mem _)

theorem jcost_iterate_mem_T {x : ℝ} (hx : x ∈ T) (n : ℕ) :
    (Cost.Jcost^[n] x) ∈ T := by
  induction n with
  | zero => simpa using hx
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact jcost_mem_T ih

theorem jcost_pi_mem_T : Cost.Jcost Real.pi ∈ T := jcost_mem_T pi_mem_T
theorem jcost_phi_mem_T : Cost.Jcost Real.goldenRatio ∈ T := jcost_mem_T phi_mem_T
theorem jcost_alphaInv_mem_T : Cost.Jcost MinimalField.alphaInv ∈ T :=
  jcost_mem_T alphaInv_mem_T

theorem cost_and_constants_share_one_countable_field :
    ∃ K : Subfield ℝ,
      (K : Set ℝ).Countable
        ∧ (∀ x ∈ K, Real.exp x ∈ K)
        ∧ (∀ x ∈ K, Real.log x ∈ K)
        ∧ (∀ x ∈ K, Cost.Jcost x ∈ K)
        ∧ Real.pi ∈ K
        ∧ Real.goldenRatio ∈ K
        ∧ Real.exp 1 ∈ K
        ∧ MinimalField.alphaInv ∈ K
        ∧ (K : Set ℝ) ≠ Set.univ :=
  ⟨T, T_countable,
    fun _ hx => T_exp_closed hx,
    fun _ hx => T_log_closed hx,
    fun _ hx => jcost_mem_T hx,
    pi_mem_T, phi_mem_T, e_mem_T, alphaInv_mem_T, T_proper⟩

end CostOnField
end PrimitiveRecognitionCalculus
end Foundation
end RecognitionPhysics.Derivation
