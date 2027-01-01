import RecognitionPhysics.Derivation.Foundation.WilsonFiniteCharacterExpansion
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

namespace RecognitionPhysics.Derivation.Foundation.WilsonFourierCompletion

open MeasureTheory Filter
open scoped BigOperators Topology
open WilsonFiniteCharacterExpansion
noncomputable section

variable {P E : Type*} [Fintype P] [Fintype E] [DecidableEq P]

def boundaryCharacter (v : E → ℤ) (x : E → Phase) : ℂ :=
  ∏ e, fourier (-(v e)) (x e)

theorem boundaryCharacter_norm (v : E → ℤ) (x : E → Phase) :
    ‖boundaryCharacter v x‖ = 1 := by
  simp only [boundaryCharacter, norm_prod, show ∀ e, ‖fourier (-(v e)) (x e)‖ = 1
    from fun e => Circle.norm_coe _, Finset.prod_const_one]

theorem integral_charged_characters (A : P → E → ℤ) (n : P → ℤ) (v : E → ℤ) :
    (∫ x : E → Phase, (∏ p, fourier (n p) (flux A x p)) *
        boundaryCharacter v x ∂linkHaar) =
      if ∀ e, charge A n e = v e then 1 else 0 := by
  classical
  simp_rw [incidence_characters, boundaryCharacter, ← Finset.prod_mul_distrib,
    ← fourier_add]
  unfold linkHaar
  rw [integral_fintype_prod_eq_prod]
  simp only [character_integral, add_neg_eq_zero]
  by_cases h : ∀ e, charge A n e = v e
  · simp only [h, if_true, Finset.prod_const_one, implies_true]
  · rw [if_neg h]
    obtain ⟨e, he⟩ := not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ e) (if_neg he)

theorem finite_charged_partition {K : Type*} [Fintype K]
    (A : P → E → ℤ) (v : E → ℤ) (index : K → ℤ) (c : P → K → ℂ) :
    (∫ x : E → Phase, (∏ p, ∑ k, c p k * fourier (index k) (flux A x p)) *
        boundaryCharacter v x ∂linkHaar) =
      ∑ n : P → K, if ∀ e, charge A (fun p => index (n p)) e = v e
        then ∏ p, c p (n p) else 0 := by
  classical
  simp_rw [Fintype.prod_sum, Finset.prod_mul_distrib, Finset.sum_mul, mul_assoc]
  rw [integral_finset_sum]
  · simp_rw [integral_const_mul, integral_charged_characters]
    simp only [mul_ite, mul_one, mul_zero]
  · intro n _
    exact (by unfold boundaryCharacter; fun_prop : Continuous (fun x : E → Phase =>
      (∏ p, c p (n p)) * ((∏ p, fourier (index (n p)) (flux A x p)) *
        boundaryCharacter v x))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

def seriesKernel (c : ℤ → ℂ) (x : Phase) : ℂ := ∑' n, c n * fourier n x

def completion (A : P → E → ℤ) (c : P → ℤ → ℂ) (v : E → ℤ) : ℂ :=
  ∫ x : E → Phase, (∏ p, seriesKernel (c p) (flux A x p)) *
    boundaryCharacter v x ∂linkHaar

def completionPartial (A : P → E → ℤ) (c : P → ℤ → ℂ)
    (v : E → ℤ) (s : Finset ℤ) : ℂ :=
  ∑ n : P → s, if ∀ e, charge A (fun p => (n p : ℤ)) e = v e
    then ∏ p, c p (n p) else 0

theorem completion_limit (A : P → E → ℤ) (c : P → ℤ → ℂ)
    (hc : ∀ p, Summable (fun n => ‖c p n‖)) (v : E → ℤ) :
    Tendsto (completionPartial A c v) atTop (𝓝 (completion A c v)) := by
  have hsum (p : P) (x : Phase) : Summable (fun n : ℤ => c p n * fourier n x) := by
    apply (hc p).of_norm_bounded
    intro n
    rw [norm_mul, show ‖fourier n x‖ = 1 from Circle.norm_coe _, mul_one]
  have hbound (p : P) (s : Finset ℤ) (x : Phase) :
      ‖∑ n ∈ s, c p n * fourier n x‖ ≤ ∑' n, ‖c p n‖ := by
    calc
      _ ≤ ∑ n ∈ s, ‖c p n * fourier n x‖ := norm_sum_le _ _
      _ = ∑ n ∈ s, ‖c p n‖ := by
        apply Finset.sum_congr rfl
        intro n _
        rw [norm_mul, show ‖fourier n x‖ = 1 from Circle.norm_coe _, mul_one]
      _ ≤ _ := (hc p).sum_le_tsum s (fun n _ => norm_nonneg _)
  have hid (s : Finset ℤ) :
      (∫ x : E → Phase, (∏ p, ∑ n ∈ s, c p n * fourier n (flux A x p)) *
        boundaryCharacter v x ∂linkHaar) = completionPartial A c v s := by
    have he (p : P) (x : Phase) : (∑ n ∈ s, c p n * fourier n x) =
        ∑ n : s, c p n * fourier (n : ℤ) x :=
      (Finset.sum_coe_sort s _).symm
    simp_rw [he]
    exact finite_charged_partition (P := P) (E := E) (K := s)
      A v (fun n : s => (n : ℤ)) (fun (p : P) (n : s) => c p n)
  have hlim : Tendsto
      (fun s : Finset ℤ => ∫ x : E → Phase,
        (∏ p, ∑ n ∈ s, c p n * fourier n (flux A x p)) *
          boundaryCharacter v x ∂linkHaar)
      atTop (𝓝 (completion A c v)) := by
    apply tendsto_integral_filter_of_norm_le_const
    · exact Eventually.of_forall (fun s =>
        (by unfold boundaryCharacter; fun_prop : Continuous (fun x : E → Phase =>
          (∏ p, ∑ n ∈ s, c p n * fourier n (flux A x p)) *
            boundaryCharacter v x)).aestronglyMeasurable)
    · refine ⟨∏ p, ∑' n, ‖c p n‖, Eventually.of_forall (fun s => ae_of_all _ (fun x => ?_))⟩
      rw [norm_mul, boundaryCharacter_norm, mul_one, norm_prod]
      exact Finset.prod_le_prod (fun _ _ => norm_nonneg _)
        (fun p _ => hbound p s (flux A x p))
    · exact ae_of_all _ (fun x => (tendsto_finset_prod _
        (fun p _ => (hsum p (flux A x p)).hasSum)).mul_const (boundaryCharacter v x))
  simpa only [hid] using hlim

theorem completion_norm_le_zero (A : P → E → ℤ) (c : P → ℤ → ℂ)
    (hk : ∀ p x, seriesKernel (c p) x = (‖seriesKernel (c p) x‖ : ℂ))
    (v : E → ℤ) :
    ‖completion A c v‖ ≤ (completion A c 0).re := by
  have he (x : E → Phase) : (∏ p, seriesKernel (c p) (flux A x p)) =
      ((∏ p, ‖seriesKernel (c p) (flux A x p)‖ : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]
    exact Finset.prod_congr rfl (fun p _ => hk p (flux A x p))
  have hz : completion A c 0 =
      ((∫ x : E → Phase, ∏ p, ‖seriesKernel (c p) (flux A x p)‖ ∂linkHaar : ℝ) : ℂ) := by
    simp only [completion, boundaryCharacter, Pi.zero_apply, neg_zero, fourier_zero,
      Finset.prod_const_one, mul_one]
    simp_rw [he]
    exact integral_complex_ofReal
  calc
    ‖completion A c v‖ ≤ ∫ x : E → Phase,
        ‖(∏ p, seriesKernel (c p) (flux A x p)) * boundaryCharacter v x‖ ∂linkHaar :=
      norm_integral_le_integral_norm _
    _ = ∫ x : E → Phase, ∏ p, ‖seriesKernel (c p) (flux A x p)‖ ∂linkHaar := by
      apply integral_congr_ae
      exact ae_of_all _ (fun x => by
        dsimp only
        rw [norm_mul, boundaryCharacter_norm, mul_one, norm_prod])
    _ = (completion A c 0).re := by rw [hz]; rfl

theorem completion_nonnegative (A : P → E → ℤ) (c : P → ℤ → ℝ)
    (hc : ∀ p, Summable (fun n => |c p n|)) (hpos : ∀ p n, 0 ≤ c p n)
    (v : E → ℤ) :
    0 ≤ (completion A (fun p n => (c p n : ℂ)) v).re ∧
      (completion A (fun p n => (c p n : ℂ)) v).im = 0 := by
  classical
  have hnorm (p : P) : Summable (fun n => ‖(c p n : ℂ)‖) := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hc p
  have hlim := completion_limit A (fun p n => (c p n : ℂ)) hnorm v
  have he (s : Finset ℤ) : completionPartial A (fun p n => (c p n : ℂ)) v s =
      ((∑ n : P → s, if ∀ e, charge A (fun p => (n p : ℤ)) e = v e
        then ∏ p, c p (n p) else 0 : ℝ) : ℂ) := by
    simp only [completionPartial, Complex.ofReal_sum, Complex.ofReal_prod,
      apply_ite, Complex.ofReal_zero]
  constructor
  · apply ge_of_tendsto (Complex.continuous_re.tendsto _ |>.comp hlim)
    exact Eventually.of_forall (fun s => by
      dsimp only [Function.comp_apply]
      rw [he, Complex.ofReal_re]
      exact Finset.sum_nonneg (fun n _ => by
        split_ifs
        · exact Finset.prod_nonneg (fun p _ => hpos p (n p))
        · exact le_rfl))
  · apply tendsto_nhds_unique (Complex.continuous_im.tendsto _ |>.comp hlim)
    have him : (Complex.im ∘ completionPartial A (fun p n => (c p n : ℂ)) v) =
        fun _ : Finset ℤ => (0 : ℝ) := by
      funext s
      change (completionPartial A (fun p n => (c p n : ℂ)) v s).im = 0
      rw [he, Complex.ofReal_im]
    rw [him]
    exact tendsto_const_nhds

end
end RecognitionPhysics.Derivation.Foundation.WilsonFourierCompletion
