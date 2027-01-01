import RecognitionPhysics.Derivation.Foundation.NativePhotonMultiSourceOperator

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonIntegerControlAverage

open scoped BigOperators InnerProductSpace
noncomputable section

section RealSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def mean (p : ι → ℝ) (u : ι → E) : E := ∑ i, p i • u i

def variance (p : ι → ℝ) (u : ι → E) : ℝ :=
  ∑ i, p i * ‖u i - mean p u‖ ^ 2

theorem mean_inner (p : ι → ℝ) (u : ι → E) (v : E) :
    ⟪mean p u, v⟫_ℝ = ∑ i, p i * ⟪u i, v⟫_ℝ := by
  simp only [mean, sum_inner, real_inner_smul_left]

theorem inner_mean (q : κ → ℝ) (u : E) (v : κ → E) :
    ⟪u, mean q v⟫_ℝ = ∑ j, q j * ⟪u, v j⟫_ℝ := by
  simp only [mean, inner_sum, real_inner_smul_right]

theorem second_moment (p : ι → ℝ) (hp : ∑ i, p i = 1) (u : ι → E) :
    ∑ i, p i * ‖u i‖ ^ 2 = ‖mean p u‖ ^ 2 + variance p u := by
  have hx : ∑ i, p i * ⟪u i, mean p u⟫_ℝ = ‖mean p u‖ ^ 2 := by
    rw [← mean_inner, real_inner_self_eq_norm_sq]
  have hv : variance p u =
      (∑ i, p i * ‖u i‖ ^ 2) - 2 * (∑ i, p i * ⟪u i, mean p u⟫_ℝ) +
        (∑ i, p i) * ‖mean p u‖ ^ 2 := by
    unfold variance
    simp only [norm_sub_sq_real, mul_add, mul_sub, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.sum_mul]
    congr 1
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hx, hp] at hv
  linarith

theorem variance_nonneg (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (u : ι → E) :
    0 ≤ variance p u :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (sq_nonneg _)

theorem independent_inner (p : ι → ℝ) (q : κ → ℝ) (u : ι → E) (v : κ → E) :
    (∑ i, ∑ j, p i * q j * ⟪u i, v j⟫_ℝ) =
      ⟪mean p u, mean q v⟫_ℝ := by
  rw [mean_inner]
  simp only [inner_mean, Finset.mul_sum, mul_assoc]

theorem independent_second_moment (p : ι → ℝ) (q : κ → ℝ)
    (hp : ∑ i, p i = 1) (hq : ∑ j, q j = 1) (u : ι → E) (v : κ → E) :
    (∑ i, ∑ j, p i * q j * ‖u i + v j‖ ^ 2) =
      ‖mean p u + mean q v‖ ^ 2 + variance p u + variance q v := by
  have he : (∑ i, ∑ j, p i * q j * ‖u i + v j‖ ^ 2) =
      (∑ i, p i * ‖u i‖ ^ 2) + (∑ j, q j * ‖v j‖ ^ 2) +
        2 * (∑ i, ∑ j, p i * q j * ⟪u i, v j⟫_ℝ) := by
    simp_rw [norm_add_sq_real, mul_add, Finset.sum_add_distrib]
    have ha : (∑ i, ∑ j, p i * q j * ‖u i‖ ^ 2) =
        ∑ i, p i * ‖u i‖ ^ 2 := by
      simp only [← Finset.sum_mul, ← Finset.mul_sum, hq, mul_one]
    have hb : (∑ i, ∑ j, p i * q j * ‖v j‖ ^ 2) =
        ∑ j, q j * ‖v j‖ ^ 2 := by
      simp only [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, hp, one_mul]
    rw [ha, hb]
    have hc : (∑ i, ∑ j, p i * q j * (2 * ⟪u i, v j⟫_ℝ)) =
        2 * (∑ i, ∑ j, p i * q j * ⟪u i, v j⟫_ℝ) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hc]
    ring
  rw [he, second_moment p hp, second_moment q hq, independent_inner,
    norm_add_sq_real]
  ring

theorem mean_neg (p : ι → ℝ) (u : ι → E) :
    mean p (fun i => -u i) = -mean p u := by
  simp only [mean, smul_neg, Finset.sum_neg_distrib]

theorem variance_neg (p : ι → ℝ) (u : ι → E) :
    variance p (fun i => -u i) = variance p u := by
  simp only [variance, mean_neg, neg_sub_neg, norm_sub_rev]

end RealSpace

section OriginalPhoton
open NativePhotonPhysicalField NativePhotonSourceHamiltonian
open NativePhotonWeightedInsertion

local instance : InnerProductSpace ℝ (Sector 1) := InnerProductSpace.complexToReal
variable {ι : Type*} [Fintype ι]

theorem photon_compensation_average {CE : ℝ} (hCE : 0 ≤ CE)
    (p : ι → ℝ) (hp : ∑ i, p i = 1) (z : ι → Sector 1) :
    (∑ i, p i * compensation hCE (z i) 1) =
      compensation hCE (∑ i, (p i : ℂ) • z i) 1 +
        variance p (fun i => sqrtOnePhoton hCE (z i)) := by
  have hm : mean p (fun i => sqrtOnePhoton hCE (z i)) =
      sqrtOnePhoton hCE (∑ i, (p i : ℂ) • z i) := by
    simp only [mean, map_sum, map_smul]
    rfl
  simpa only [compensation, one_pow, one_mul, hm] using
    second_moment p hp (fun i => sqrtOnePhoton hCE (z i))

theorem photon_compensation_average_ge {CE : ℝ} (hCE : 0 ≤ CE)
    (p : ι → ℝ) (hp : ∑ i, p i = 1) (hp0 : ∀ i, 0 ≤ p i)
    (z : ι → Sector 1) :
    compensation hCE (∑ i, (p i : ℂ) • z i) 1 ≤
      ∑ i, p i * compensation hCE (z i) 1 := by
  rw [photon_compensation_average hCE p hp]
  exact le_add_of_nonneg_right (variance_nonneg p hp0 _)

theorem photon_pair_compensation_average {κ : Type*} [Fintype κ]
    {CE : ℝ} (hCE : 0 ≤ CE) (p : ι → ℝ) (q : κ → ℝ)
    (hp : ∑ i, p i = 1) (hq : ∑ j, q j = 1)
    (zA : ι → Sector 1) (zD : κ → Sector 1) :
    (∑ i, ∑ j, p i * q j * compensation hCE (zA i + zD j) 1) =
      compensation hCE
        ((∑ i, (p i : ℂ) • zA i) + (∑ j, (q j : ℂ) • zD j)) 1 +
      variance p (fun i => sqrtOnePhoton hCE (zA i)) +
      variance q (fun j => sqrtOnePhoton hCE (zD j)) := by
  have hmA : mean p (fun i => sqrtOnePhoton hCE (zA i)) =
      sqrtOnePhoton hCE (∑ i, (p i : ℂ) • zA i) := by
    simp only [mean, map_sum, map_smul]
    rfl
  have hmD : mean q (fun j => sqrtOnePhoton hCE (zD j)) =
      sqrtOnePhoton hCE (∑ j, (q j : ℂ) • zD j) := by
    simp only [mean, map_sum, map_smul]
    rfl
  simpa only [compensation, one_pow, one_mul, map_add, hmA, hmD] using
    independent_second_moment p q hp hq
      (fun i => sqrtOnePhoton hCE (zA i)) (fun j => sqrtOnePhoton hCE (zD j))

end OriginalPhoton
end
end RecognitionPhysics.Derivation.Foundation.NativePhotonIntegerControlAverage
