import RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps.PositiveCornerNormalization

noncomputable section
namespace RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
open Matrix
open scoped BigOperators ComplexOrder MatrixOrder

theorem four_vector_dependence_small {B : Type*} [Fintype B]
    (hd : Fintype.card B ≤ 3) (a b c d : B → ℂ) :
    ∃ k : Fin 4 → ℂ, k ≠ 0 ∧ fourColumns a b c d *ᵥ k = 0 := by
  have hli : ¬LinearIndependent ℂ (![a,b,c,d] : Fin 4 → B → ℂ) := by
    intro h
    have he := h.fintype_card_le_finrank
    rw [Module.finrank_fintype_fun_eq_card] at he
    norm_num at he
    omega
  obtain ⟨k, hk, j, hj⟩ := Fintype.not_linearIndependent_iff.mp hli
  refine ⟨k, fun h => hj (by simp only [h, Pi.zero_apply]), ?_⟩
  ext i
  have hi := congrFun hk i
  simpa [fourColumns, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, mul_comm] using hi

theorem matrix_coefficient_dependence_small {B : Type*} [Fintype B]
    (hd : Fintype.card B ≤ 3) (M : Operator B) (x y : B → ℂ)
    (hxy : ∀ r s : ℂ, r • x + s • y = 0 → r = 0 ∧ s = 0) :
    ∃ α β γ δ : ℂ, (α ≠ 0 ∨ γ ≠ 0) ∧
      α • (Mᴴ *ᵥ y) + β • x + γ • (M *ᵥ x) + δ • y = 0 := by
  obtain ⟨k, hne, hk⟩ := four_vector_dependence_small hd (Mᴴ *ᵥ y) x (M *ᵥ x) y
  have hr : k 0 • (Mᴴ *ᵥ y) + k 1 • x + k 2 • (M *ᵥ x) + k 3 • y = 0 := by
    ext i
    have hi := congrFun hk i
    simpa [fourColumns, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_assoc, mul_comm] using hi
  refine ⟨k 0, k 1, k 2, k 3, ?_, hr⟩
  by_contra hc
  push_neg at hc
  have hp := hxy (k 1) (k 3) (by simpa only [hc.1, hc.2, zero_smul,
    zero_add, add_zero] using hr)
  apply hne
  ext i
  fin_cases i <;> simp [hc.1, hc.2, hp.1, hp.2]

theorem rank_one_phased_shift_small {B : Type*} [Fintype B]
    (hd : Fintype.card B ≤ 3) (M : Operator B) (x y : B → ℂ)
    (hc : Mᴴ * M - M * Mᴴ = pure y - pure x)
    (hn : star x ⬝ᵥ x = star y ⬝ᵥ y)
    (hxy : ∀ r s : ℂ, r • x + s • y = 0 → r = 0 ∧ s = 0) :
    ∃ x' y' : B → ℂ, ∃ τ : ℂ,
      pure x' = pure x ∧ pure y' = pure y ∧
      M *ᵥ x' - τ • x' = Mᴴ *ᵥ y' - star τ • y' := by
  obtain ⟨α, β, γ, δ, hne, hr⟩ := matrix_coefficient_dependence_small hd M x y hxy
  obtain ⟨p, q, hp, hq, hrel⟩ := rephase_matrix_dependence M x y α β γ δ hr
  have hpx := pure_unit_phase p x hp
  have hqy := pure_unit_phase q y hq
  have hc' : Mᴴ * M - M * Mᴴ = pure (q • y) - pure (p • x) := by
    rwa [hqy, hpx]
  have hn' : star (p • x) ⬝ᵥ (p • x) = star (q • y) ⬝ᵥ (q • y) := by
    rwa [pairing_unit_phase p x hp, pairing_unit_phase q y hq]
  have hsum : ‖α‖ + ‖γ‖ ≠ 0 := by
    rcases hne with hα | hγ
    · have := norm_pos_iff.mpr hα
      have := norm_nonneg γ
      linarith
    · have := norm_pos_iff.mpr hγ
      have := norm_nonneg α
      linarith
  obtain ⟨τ, ht⟩ := shift_relation_of_real_dependence M (p • x) (q • y)
    hc' hn' ‖α‖ ‖γ‖ (β * star p) (-δ * star q) hsum hrel
  exact ⟨p • x, q • y, τ, hpx, hqy, ht⟩

end RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
