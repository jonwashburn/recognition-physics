import Mathlib

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Quantum.OpenPosting

open scoped InnerProductSpace

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

structure EndRead (A : E →ₗ[𝕜] E) : Prop where
  kept : ∀ x y, ⟪A x, y⟫_𝕜 = ⟪x, A y⟫_𝕜
  twice : ∀ x, A (A x) = x

noncomputable def correlation (ψ : E) (A B : E →ₗ[𝕜] E) : ℝ := RCLike.re ⟪ψ, A (B ψ)⟫_𝕜

theorem EndRead.norm_eq {A : E →ₗ[𝕜] E} (hA : EndRead A) (x : E) : ‖A x‖ = ‖x‖ := by
  have h2 : ‖A x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), ← inner_self_eq_norm_sq (𝕜 := 𝕜), hA.kept, hA.twice]
  nlinarith [norm_nonneg (A x), norm_nonneg x]

theorem EndRead.neg {A : E →ₗ[𝕜] E} (hA : EndRead A) : EndRead (-A) where
  kept x y := by rw [LinearMap.neg_apply, LinearMap.neg_apply, inner_neg_left, inner_neg_right, hA.kept]
  twice x := by rw [LinearMap.neg_apply, LinearMap.neg_apply, map_neg, neg_neg, hA.twice]

theorem joint_read {A B : E →ₗ[𝕜] E} (hA : EndRead A) (hB : EndRead B) (hAB : ∀ x, A (B x) = B (A x)) :
    EndRead (A ∘ₗ B) where
  kept x y := by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hA.kept, hB.kept, hAB]
  twice x := by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hAB (A (B x)), hA.twice, hB.twice]

theorem correlation_eq {A B : E →ₗ[𝕜] E} (hA : EndRead A) (ψ : E) :
    correlation ψ A B = RCLike.re ⟪A ψ, B ψ⟫_𝕜 := by
  rw [correlation, hA.kept]

theorem correlation_neg_left (ψ : E) (A B : E →ₗ[𝕜] E) : correlation ψ (-A) B = - correlation ψ A B := by
  rw [correlation, correlation, LinearMap.neg_apply, inner_neg_right, map_neg]

noncomputable def chsh (ψ : E) (A₀ A₁ B₀ B₁ : E →ₗ[𝕜] E) : ℝ :=
  correlation ψ A₀ B₀ + correlation ψ A₀ B₁ + correlation ψ A₁ B₀ - correlation ψ A₁ B₁

theorem chsh_le {ψ : E} (hψ : ‖ψ‖ = 1) {A₀ A₁ B₀ B₁ : E →ₗ[𝕜] E} (hA₀ : EndRead A₀) (hA₁ : EndRead A₁)
    (hB₀ : EndRead B₀) (hB₁ : EndRead B₁) : chsh ψ A₀ A₁ B₀ B₁ ≤ 2 * Real.sqrt 2 := by
  have e : chsh ψ A₀ A₁ B₀ B₁ =
      RCLike.re ⟪A₀ ψ, B₀ ψ + B₁ ψ⟫_𝕜 + RCLike.re ⟪A₁ ψ, B₀ ψ - B₁ ψ⟫_𝕜 := by
    rw [chsh, correlation_eq hA₀, correlation_eq hA₀, correlation_eq hA₁, correlation_eq hA₁,
      inner_add_right, inner_sub_right, map_add, map_sub]
    ring
  have h1 : RCLike.re ⟪A₀ ψ, B₀ ψ + B₁ ψ⟫_𝕜 ≤ ‖B₀ ψ + B₁ ψ‖ := by
    have := (RCLike.re_le_norm _).trans (norm_inner_le_norm (𝕜 := 𝕜) (A₀ ψ) (B₀ ψ + B₁ ψ))
    rwa [hA₀.norm_eq, hψ, one_mul] at this
  have h2 : RCLike.re ⟪A₁ ψ, B₀ ψ - B₁ ψ⟫_𝕜 ≤ ‖B₀ ψ - B₁ ψ‖ := by
    have := (RCLike.re_le_norm _).trans (norm_inner_le_norm (𝕜 := 𝕜) (A₁ ψ) (B₀ ψ - B₁ ψ))
    rwa [hA₁.norm_eq, hψ, one_mul] at this
  have hpar : ‖B₀ ψ + B₁ ψ‖ * ‖B₀ ψ + B₁ ψ‖ + ‖B₀ ψ - B₁ ψ‖ * ‖B₀ ψ - B₁ ψ‖ = 4 := by
    rw [parallelogram_law_with_norm 𝕜, hB₀.norm_eq, hB₁.norm_eq, hψ]
    norm_num
  have hs : (2 * Real.sqrt 2) ^ 2 = 8 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hsum : ‖B₀ ψ + B₁ ψ‖ + ‖B₀ ψ - B₁ ψ‖ ≤ 2 * Real.sqrt 2 := by
    nlinarith [norm_nonneg (B₀ ψ + B₁ ψ), norm_nonneg (B₀ ψ - B₁ ψ), Real.sqrt_nonneg 2,
      sq_nonneg (‖B₀ ψ + B₁ ψ‖ - ‖B₀ ψ - B₁ ψ‖)]
  linarith

theorem abs_chsh_le {ψ : E} (hψ : ‖ψ‖ = 1) {A₀ A₁ B₀ B₁ : E →ₗ[𝕜] E} (hA₀ : EndRead A₀) (hA₁ : EndRead A₁)
    (hB₀ : EndRead B₀) (hB₁ : EndRead B₁) : |chsh ψ A₀ A₁ B₀ B₁| ≤ 2 * Real.sqrt 2 := by
  have hneg : chsh ψ (-A₀) (-A₁) B₀ B₁ = - chsh ψ A₀ A₁ B₀ B₁ := by
    rw [chsh, chsh, correlation_neg_left, correlation_neg_left, correlation_neg_left, correlation_neg_left]
    ring
  have h1 := chsh_le hψ hA₀ hA₁ hB₀ hB₁
  have h2 := chsh_le hψ hA₀.neg hA₁.neg hB₀ hB₁
  rw [hneg] at h2
  exact abs_le.mpr ⟨by linarith, h1⟩

def TwoEnds (ψ : E) (A₀ A₁ B₀ B₁ : E →ₗ[𝕜] E) : Prop :=
  ‖ψ‖ = 1 ∧ EndRead A₀ ∧ EndRead A₁ ∧ EndRead B₀ ∧ EndRead B₁ ∧
    (∀ x, A₀ (B₀ x) = B₀ (A₀ x)) ∧ (∀ x, A₀ (B₁ x) = B₁ (A₀ x)) ∧
    (∀ x, A₁ (B₀ x) = B₀ (A₁ x)) ∧ (∀ x, A₁ (B₁ x) = B₁ (A₁ x))

theorem given_two_ends_the_ceiling {ψ : E} {A₀ A₁ B₀ B₁ : E →ₗ[𝕜] E} (h : TwoEnds ψ A₀ A₁ B₀ B₁) :
    |chsh ψ A₀ A₁ B₀ B₁| ≤ 2 * Real.sqrt 2 ∧ EndRead (A₀ ∘ₗ B₀) ∧ EndRead (A₀ ∘ₗ B₁) ∧
      EndRead (A₁ ∘ₗ B₀) ∧ EndRead (A₁ ∘ₗ B₁) := by
  obtain ⟨hψ, hA₀, hA₁, hB₀, hB₁, c00, c01, c10, c11⟩ := h
  exact ⟨abs_chsh_le hψ hA₀ hA₁ hB₀ hB₁, joint_read hA₀ hB₀ c00, joint_read hA₀ hB₁ c01,
    joint_read hA₁ hB₀ c10, joint_read hA₁ hB₁ c11⟩

end RecognitionPhysics.Derivation.Quantum.OpenPosting
