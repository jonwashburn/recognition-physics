import RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps.UnitPhase

noncomputable section
namespace RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
open Matrix
open scoped BigOperators ComplexOrder MatrixOrder

theorem four_vector_dependence (a b c d : Fin 3 → ℂ) :
    ∃ k : Fin 4 → ℂ, k ≠ 0 ∧ fourColumns a b c d *ᵥ k = 0 := by
  have hli : ¬LinearIndependent ℂ (![a,b,c,d] : Fin 4 → Fin 3 → ℂ) := by
    intro h
    have hd := h.fintype_card_le_finrank
    norm_num [Module.finrank_fintype_fun_eq_card] at hd
  obtain ⟨k, hk, j, hj⟩ := Fintype.not_linearIndependent_iff.mp hli
  refine ⟨k, fun h => hj (by simp only [h, Pi.zero_apply]), ?_⟩
  ext i
  have hi := congrFun hk i
  simpa [fourColumns, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, mul_comm] using hi

theorem matrix_coefficient_dependence (M : Operator (Fin 3)) (x y : Fin 3 → ℂ)
    (hxy : ∀ r s : ℂ, r • x + s • y = 0 → r = 0 ∧ s = 0) :
    ∃ α β γ δ : ℂ, (α ≠ 0 ∨ γ ≠ 0) ∧
      α • (Mᴴ *ᵥ y) + β • x + γ • (M *ᵥ x) + δ • y = 0 := by
  obtain ⟨k, hne, hk⟩ := four_vector_dependence (Mᴴ *ᵥ y) x (M *ᵥ x) y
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

theorem rephase_matrix_dependence {B : Type*} [Fintype B]
    (M : Operator B) (x y : B → ℂ) (α β γ δ : ℂ)
    (hr : α • (Mᴴ *ᵥ y) + β • x + γ • (M *ᵥ x) + δ • y = 0) :
    ∃ p q : ℂ, p * star p = 1 ∧ q * star q = 1 ∧
      (‖α‖ : ℂ) • (Mᴴ *ᵥ (q • y)) + (β * star p) • (p • x) =
        (‖γ‖ : ℂ) • (M *ᵥ (p • x)) + (-δ * star q) • (q • y) := by
  obtain ⟨q, hq, hα⟩ := exists_unit_phase α
  obtain ⟨p, hp, hγ⟩ := exists_unit_phase (-γ)
  have hγ' : γ = -(‖γ‖ : ℂ) * p := by
    rw [norm_neg] at hγ
    linear_combination -hγ
  refine ⟨p, q, hp, hq, ?_⟩
  ext i
  have hi := congrFun hr i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
  rw [hα, hγ'] at hi
  simp only [Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination hi + (β * x i) * hp + (δ * y i) * hq

theorem shift_relation_of_real_dependence {B : Type*} [Fintype B]
    (M : Operator B) (x y : B → ℂ)
    (hc : Mᴴ * M - M * Mᴴ = pure y - pure x)
    (hn : star x ⬝ᵥ x = star y ⬝ᵥ y) (a c : ℝ) (β δ : ℂ)
    (hne : a + c ≠ 0)
    (h1 : (a : ℂ) • (Mᴴ *ᵥ y) + β • x =
      (c : ℂ) • (M *ᵥ x) + δ • y) :
    ∃ τ : ℂ, M *ᵥ x - τ • x = Mᴴ *ᵥ y - star τ • y := by
  have hz : fourColumns (Mᴴ *ᵥ y) x (M *ᵥ x) y *ᵥ
      ![(a : ℂ), β, -(c : ℂ), -δ] = 0 := by
    ext i
    have hi := congrFun h1 i
    simp [fourColumns, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    linear_combination hi
  have hs := rank_one_four_columns_kernel M x y hc hn _ hz
  apply shift_relation_of_swapped_dependence M x y a c β δ hne h1
  ext i
  have hi := congrFun hs i
  simp [fourColumns, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
    Pi.star_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
  simp only [starRingEnd_apply] at hi ⊢
  linear_combination -hi

theorem rank_one_phased_shift (M : Operator (Fin 3)) (x y : Fin 3 → ℂ)
    (hc : Mᴴ * M - M * Mᴴ = pure y - pure x)
    (hn : star x ⬝ᵥ x = star y ⬝ᵥ y)
    (hxy : ∀ r s : ℂ, r • x + s • y = 0 → r = 0 ∧ s = 0) :
    ∃ x' y' : Fin 3 → ℂ, ∃ τ : ℂ,
      pure x' = pure x ∧ pure y' = pure y ∧
      M *ᵥ x' - τ • x' = Mᴴ *ᵥ y' - star τ • y' := by
  obtain ⟨α, β, γ, δ, hne, hr⟩ := matrix_coefficient_dependence M x y hxy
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
