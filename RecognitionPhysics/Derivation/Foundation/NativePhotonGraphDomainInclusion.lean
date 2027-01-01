import RecognitionPhysics.Derivation.Foundation.NativePhotonUnboundedDirectSum

noncomputable section
namespace RecognitionPhysics.Derivation.Foundation.NativePhotonGraphDomainInclusion

open NativePhotonUnboundedDirectSum
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 100000

variable {ι E : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem mem_domain_of_graph_bound (A B : ι → E →ₗ.[ℂ] E)
    (C : ℝ) (hC : 0 ≤ C)
    (hm : ∀ (i : ι) (v : (A i).domain), (v : E) ∈ (B i).domain)
    (hb : ∀ (i : ι) (v : (A i).domain),
      ‖B i ⟨(v : E), hm i v⟩‖ ≤ C * (‖A i v‖ + ‖(v : E)‖))
    (ψ : (operator A).domain) :
    (ψ : Carrier ι E) ∈ (operator B).domain := by
  obtain ⟨hp, hsA⟩ := ψ.property
  have hp' (i : ι) : (ψ : Carrier ι E) i ∈ (B i).domain :=
    hm i ⟨(ψ : Carrier ι E) i, hp i⟩
  refine ⟨hp', ?_⟩
  have hsumA : Summable (fun i : ι =>
      ‖A i ⟨(ψ : Carrier ι E) i, hp i⟩‖ ^ (2 : ℕ)) := by
    simpa using (hsA.summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal))
  have hsumψ : Summable (fun i : ι => ‖(ψ : Carrier ι E) i‖ ^ (2 : ℕ)) := by
    simpa using ((lp.memℓp (ψ : Carrier ι E)).summable
      (by norm_num : 0 < (2 : ℝ≥0∞).toReal))
  have hmajor : Summable (fun i : ι =>
      (2 * C ^ 2) * ‖A i ⟨(ψ : Carrier ι E) i, hp i⟩‖ ^ (2 : ℕ) +
      (2 * C ^ 2) * ‖(ψ : Carrier ι E) i‖ ^ (2 : ℕ)) :=
    (hsumA.mul_left _).add (hsumψ.mul_left _)
  apply memℓp_gen
  simpa using Summable.of_nonneg_of_le
    (fun i : ι => sq_nonneg ‖B i ⟨(ψ : Carrier ι E) i, hp' i⟩‖)
    (fun i => by
      let x := ‖A i ⟨(ψ : Carrier ι E) i, hp i⟩‖
      let y := ‖(ψ : Carrier ι E) i‖
      let w := ‖B i ⟨(ψ : Carrier ι E) i, hp' i⟩‖
      have hw : w ≤ C * (x + y) := hb i ⟨(ψ : Carrier ι E) i, hp i⟩
      have hsq : w ^ 2 ≤ (C * (x + y)) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC
          (add_nonneg (norm_nonneg _) (norm_nonneg _)))).2 hw
      have hxy : (x + y) ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 := by
        nlinarith only [sq_nonneg (x - y)]
      calc
        w ^ 2 ≤ (C * (x + y)) ^ 2 := hsq
        _ = C ^ 2 * (x + y) ^ 2 := by ring
        _ ≤ C ^ 2 * (2 * x ^ 2 + 2 * y ^ 2) :=
          mul_le_mul_of_nonneg_left hxy (sq_nonneg C)
        _ = (2 * C ^ 2) * x ^ 2 + (2 * C ^ 2) * y ^ 2 := by ring)
    hmajor

end RecognitionPhysics.Derivation.Foundation.NativePhotonGraphDomainInclusion
