import RecognitionPhysics.Derivation.Foundation.WilsonSourceConditionalTransfer

namespace RecognitionPhysics.Derivation.Foundation.WilsonPrecisionResampling
open RecognitionPhysics.Derivation.Foundation.WilsonConditionalInverseComparison
open RecognitionPhysics.Derivation.Foundation.WilsonSourceConditionalTransfer
open scoped InnerProductSpace
open MeasureTheory
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem inverse_energy_difference (A : E →ₗ[ℝ] E) (hA : StrictPositive A)
    (hsym : A.IsSymmetric) (z h : E) (c : ℝ)
    (hB : StrictPositive (update A z c)) :
    ⟪h, inverse A hA h⟫_ℝ - ⟪h, inverse (update A z c) hB h⟫_ℝ =
      c * ⟪z, inverse A hA h⟫_ℝ *
        ⟪z, inverse (update A z c) hB h⟫_ℝ := by
  let u := inverse A hA h
  let v := inverse (update A z c) hB h
  have hu : A u = h := inverse_equation A hA h
  have hv : A v + (c * ⟪z, v⟫_ℝ) • z = h :=
    inverse_equation (update A z c) hB h
  have hpair := congrArg (fun x => ⟪u, x⟫_ℝ) hv
  dsimp only at hpair
  rw [inner_add_right, inner_smul_right, ← hsym, hu,
    ← real_inner_comm u z, ← real_inner_comm u h] at hpair
  change ⟪h, u⟫_ℝ - ⟪h, v⟫_ℝ = c * ⟪z, u⟫_ℝ * ⟪z, v⟫_ℝ
  nlinarith [hpair]

theorem fourth_product_bound (a d : ℝ) :
    a ^ 2 * d ^ 2 ≤ (a ^ 4 + d ^ 4) / 2 := by
  nlinarith [sq_nonneg (a ^ 2 - d ^ 2)]

theorem squared_update_bound (b c a d : ℝ) (hc : c ^ 2 ≤ b ^ 2) :
    (c * a * d) ^ 2 ≤ b ^ 2 / 2 * (a ^ 4 + d ^ 4) := by
  have h1 := mul_le_mul_of_nonneg_right hc
    (show 0 ≤ a ^ 2 * d ^ 2 by positivity)
  have h2 := mul_le_mul_of_nonneg_left (fourth_product_bound a d)
    (sq_nonneg b)
  nlinarith [h1, h2]

theorem interval_change_bound (b s t : ℝ)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hsb : s ≤ b) (htb : t ≤ b) :
    (s - t) ^ 2 ≤ b ^ 2 := by
  have h1 : 0 ≤ b - (s - t) := by linarith
  have h2 : 0 ≤ b + (s - t) := by linarith
  nlinarith [mul_nonneg h1 h2]

theorem native_energy_resampling_bound (A : E →ₗ[ℝ] E)
    (hA : StrictPositive A) (hsym : A.IsSymmetric) (z h : E)
    (b s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (hsb : s ≤ b) (htb : t ≤ b)
    (hB : StrictPositive (update A z (s - t))) :
    (⟪h, inverse A hA h⟫_ℝ -
        ⟪h, inverse (update A z (s - t)) hB h⟫_ℝ) ^ 2 ≤
      b ^ 2 / 2 * (⟪z, inverse A hA h⟫_ℝ ^ 4 +
        ⟪z, inverse (update A z (s - t)) hB h⟫_ℝ ^ 4) := by
  rw [inverse_energy_difference A hA hsym z h (s - t) hB]
  exact squared_update_bound b (s - t) _ _
    (interval_change_bound b s t hs ht hsb htb)

theorem stationary_pair_integral_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (b : ℝ) (delta a d : Ω → ℝ)
    (hdelta : Integrable (fun x => (delta x) ^ 2) μ)
    (ha : Integrable (fun x => (a x) ^ 4) μ)
    (hd : Integrable (fun x => (d x) ^ 4) μ)
    (hpoint : ∀ x, (delta x) ^ 2 ≤ b ^ 2 / 2 * ((a x) ^ 4 + (d x) ^ 4))
    (hstationary : (∫ x, (d x) ^ 4 ∂μ) = ∫ x, (a x) ^ 4 ∂μ) :
    (1 / 2 : ℝ) * (∫ x, (delta x) ^ 2 ∂μ) ≤
      b ^ 2 / 2 * (∫ x, (a x) ^ 4 ∂μ) := by
  have h := integral_mono hdelta ((ha.add hd).const_mul (b ^ 2 / 2)) hpoint
  rw [integral_const_mul] at h
  simp only [Pi.add_apply] at h
  rw [integral_add ha hd, hstationary] at h
  linarith

end
end RecognitionPhysics.Derivation.Foundation.WilsonPrecisionResampling
