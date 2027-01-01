import RecognitionPhysics.Consciousness.FiniteDecisionRecovery

namespace RecognitionPhysics.Consciousness.SpectralKrausNormalization

open RecognitionPhysics.Consciousness.KrausScalarGramRecovery
open scoped BigOperators ComplexOrder

noncomputable section

variable {I O A : Type*} [Fintype I] [Fintype O] [Fintype A]
  [DecidableEq I] [DecidableEq O] [DecidableEq A]

def normalizedKraus (L : A → Matrix O I ℂ) (p : A → ℝ)
    (a : {a // p a ≠ 0}) : Matrix O I ℂ :=
  ((Real.sqrt (p a) : ℂ)⁻¹) • L a

def normalizedWeight (p : A → ℝ) (a : {a // p a ≠ 0}) : ℂ := p a

theorem normalization_coefficient {x : ℝ} (hx : 0 ≤ x) (hne : x ≠ 0) :
    (x : ℂ) * ((Real.sqrt x : ℂ)⁻¹ * (Real.sqrt x : ℂ)⁻¹) = 1 := by
  have hn : (Real.sqrt x : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne hx (Ne.symm hne)))
  have hs : (Real.sqrt x : ℂ) ^ 2 = (x : ℂ) := by
    exact_mod_cast Real.sq_sqrt hx
  field_simp
  exact hs.symm

theorem normalizedKraus_gram
    (L : A → Matrix O I ℂ) (p : A → ℝ) (hp : ∀ a, 0 ≤ p a)
    (hgram : ∀ a b, (L a).conjTranspose * L b =
      (if a = b then (p a : ℂ) else 0) • (1 : Matrix I I ℂ))
    (a b : {a // p a ≠ 0}) :
    (normalizedKraus L p a).conjTranspose * normalizedKraus L p b =
      if a = b then 1 else 0 := by
  by_cases hab : a = b
  · subst b
    simp only [normalizedKraus, Matrix.conjTranspose_smul, Matrix.smul_mul,
      Matrix.mul_smul, hgram, ite_true, smul_smul, Complex.star_def,
      map_inv₀, Complex.conj_ofReal]
    have hc := normalization_coefficient (hp a) a.property
    rw [show ((Real.sqrt (p a) : ℂ)⁻¹ * ((Real.sqrt (p a) : ℂ)⁻¹ * (p a : ℂ))) = 1
      by linear_combination hc]
    simp
  · have hv : a.val ≠ b.val := fun h => hab (Subtype.ext h)
    simp [normalizedKraus, Matrix.conjTranspose_smul, Matrix.smul_mul,
      Matrix.mul_smul, hgram, hv, hab]

theorem zero_weight_kraus_zero
    (L : A → Matrix O I ℂ) (p : A → ℝ)
    (hgram : ∀ a b, (L a).conjTranspose * L b =
      (if a = b then (p a : ℂ) else 0) • (1 : Matrix I I ℂ))
    (a : A) (ha : p a = 0) : L a = 0 := by
  apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
  simp [hgram a a, ha]

theorem normalizedWeight_sum (p : A → ℝ) (hsum : ∑ a, (p a : ℂ) = 1) :
    ∑ a : {a // p a ≠ 0}, normalizedWeight p a = 1 := by
  classical
  have hs := Fintype.sum_subtype_add_sum_subtype (fun a => p a ≠ 0)
    (fun a => (p a : ℂ))
  have hz : ∑ a : {a // ¬p a ≠ 0}, (p a : ℂ) = 0 := by
    apply Finset.sum_eq_zero
    intro a _
    simp [not_not.mp a.property]
  simpa only [normalizedWeight, hz, add_zero, hsum] using hs

theorem normalizedKraus_branch
    (L : A → Matrix O I ℂ) (p : A → ℝ) (hp : ∀ a, 0 ≤ p a)
    (a : {a // p a ≠ 0}) (X : Matrix I I ℂ) :
    normalizedWeight p a •
      (normalizedKraus L p a * X * (normalizedKraus L p a).conjTranspose) =
      L a * X * (L a).conjTranspose := by
  simp only [normalizedWeight, normalizedKraus, Matrix.conjTranspose_smul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.star_def,
    map_inv₀, Complex.conj_ofReal]
  rw [normalization_coefficient (hp a) a.property, one_smul]

theorem normalizedKraus_report
    (L : A → Matrix O I ℂ) (p : A → ℝ) (hp : ∀ a, 0 ≤ p a)
    (hgram : ∀ a b, (L a).conjTranspose * L b =
      (if a = b then (p a : ℂ) else 0) • (1 : Matrix I I ℂ))
    (X : Matrix I I ℂ) :
    krausReport L X = ∑ a : {a // p a ≠ 0}, normalizedWeight p a •
      (normalizedKraus L p a * X * (normalizedKraus L p a).conjTranspose) := by
  classical
  simp_rw [normalizedKraus_branch L p hp]
  have hs := Fintype.sum_subtype_add_sum_subtype (fun a => p a ≠ 0)
    (fun a => L a * X * (L a).conjTranspose)
  have hz : ∑ a : {a // ¬p a ≠ 0}, L a * X * (L a).conjTranspose = 0 := by
    apply Finset.sum_eq_zero
    intro a _
    rw [zero_weight_kraus_zero L p hgram a (not_not.mp a.property)]
    simp
  simpa only [hz, add_zero, krausReport] using hs.symm

end
end RecognitionPhysics.Consciousness.SpectralKrausNormalization
