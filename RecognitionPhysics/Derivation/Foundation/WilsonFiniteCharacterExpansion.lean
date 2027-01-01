import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.Unique

namespace RecognitionPhysics.Derivation.Foundation.WilsonFiniteCharacterExpansion

open MeasureTheory
open MeasureTheory.Measure
open scoped BigOperators
noncomputable section

abbrev Phase := AddCircle (2 * Real.pi)
instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def phaseHaar : Measure Phase := AddCircle.haarAddCircle
  deriving IsAddHaarMeasure

instance : IsProbabilityMeasure phaseHaar := inferInstanceAs
  (IsProbabilityMeasure (@AddCircle.haarAddCircle (2 * Real.pi) _))

variable {P E : Type*} [Fintype P] [Fintype E] [DecidableEq P]

def linkHaar : Measure (E → Phase) := Measure.pi (fun _ => phaseHaar)

instance : IsProbabilityMeasure (linkHaar (E := E)) := inferInstanceAs
  (IsProbabilityMeasure (Measure.pi (fun _ : E => phaseHaar)))

def flux (A : P → E → ℤ) (x : E → Phase) (p : P) : Phase :=
  ∑ e, A p e • x e

def charge (A : P → E → ℤ) (n : P → ℤ) (e : E) : ℤ :=
  ∑ p, n p * A p e

theorem incidence_pairing (A : P → E → ℤ) (n : P → ℤ) (x : E → Phase) :
    (∑ p, n p • flux A x p) = ∑ e, charge A n e • x e := by
  simp only [flux, charge, Finset.smul_sum, ← mul_smul, Finset.sum_smul]
  exact Finset.sum_comm

theorem character_sum {ι : Type*} (s : Finset ι) (x : ι → Phase) :
    fourier 1 (∑ i ∈ s, x i) = ∏ i ∈ s, fourier 1 (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, Finset.prod_empty, fourier_eval_zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    simpa only [fourier_apply, one_zsmul, AddCircle.toCircle_add,
      Circle.coe_mul] using congrArg (fun z : ℂ => fourier 1 (x i) * z) ih

theorem character_zsmul (n : ℤ) (x : Phase) :
    fourier 1 (n • x) = fourier n x := by
  simp only [fourier_apply, one_zsmul]

theorem incidence_characters (A : P → E → ℤ) (n : P → ℤ) (x : E → Phase) :
    (∏ p, fourier (n p) (flux A x p)) = ∏ e, fourier (charge A n e) (x e) := by
  calc
    _ = fourier 1 (∑ p, n p • flux A x p) := by
      rw [character_sum]
      simp only [character_zsmul]
    _ = fourier 1 (∑ e, charge A n e • x e) := by rw [incidence_pairing]
    _ = _ := by rw [character_sum]; simp only [character_zsmul]

theorem character_integral (n : ℤ) :
    (∫ x : Phase, fourier n x ∂phaseHaar) = if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · subst n
    simp only [fourier_zero, if_true, integral_const, probReal_univ, one_smul]
  · rw [if_neg hn]
    exact integral_eq_zero_of_add_right_eq_neg
      (fourier_add_half_inv_index hn (by positivity))

theorem integral_incidence_characters (A : P → E → ℤ) (n : P → ℤ) :
    (∫ x : E → Phase, ∏ p, fourier (n p) (flux A x p) ∂linkHaar) =
      if ∀ e, charge A n e = 0 then 1 else 0 := by
  classical
  simp_rw [incidence_characters]
  unfold linkHaar
  rw [integral_fintype_prod_eq_prod]
  simp only [character_integral]
  by_cases hn : ∀ e, charge A n e = 0
  · simp only [hn, if_true, Finset.prod_const_one, implies_true]
  · rw [if_neg hn]
    obtain ⟨e, he⟩ := not_forall.mp hn
    exact Finset.prod_eq_zero (Finset.mem_univ e) (if_neg he)

@[fun_prop] theorem continuous_flux (A : P → E → ℤ) (p : P) :
    Continuous (fun x : E → Phase => flux A x p) := by
  unfold flux
  fun_prop

theorem finite_character_partition {K : Type*} [Fintype K]
    (A : P → E → ℤ) (index : K → ℤ) (c : P → K → ℂ) :
    (∫ x : E → Phase, ∏ p, ∑ k, c p k * fourier (index k) (flux A x p) ∂linkHaar) =
      ∑ n : P → K, if ∀ e, charge A (fun p => index (n p)) e = 0
        then ∏ p, c p (n p) else 0 := by
  classical
  simp_rw [Fintype.prod_sum, Finset.prod_mul_distrib]
  rw [integral_finset_sum]
  · simp_rw [integral_const_mul, integral_incidence_characters]
    simp only [mul_ite, mul_one, mul_zero]
  · intro n _
    exact (by fun_prop : Continuous (fun x : E → Phase =>
      (∏ p, c p (n p)) * ∏ p, fourier (index (n p)) (flux A x p))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

end
end RecognitionPhysics.Derivation.Foundation.WilsonFiniteCharacterExpansion
