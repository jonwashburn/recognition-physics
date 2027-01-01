import Mathlib

namespace RecognitionPhysics
namespace Gravity
namespace SevenGaps
namespace Title1QuantumGaussian

open MeasureTheory Complex Matrix Filter Topology
open scoped Real

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

noncomputable section

theorem integrable_sq_mul_cexp_neg_mul_sq {b : ℂ} (hb : 0 < b.re) :
    Integrable fun x : ℝ => (x : ℂ) ^ 2 * cexp (-b * (x : ℂ) ^ 2) := by
  refine ⟨((continuous_ofReal.pow 2).mul (Complex.continuous_exp.comp
    (continuous_const.mul (continuous_ofReal.pow 2)))).aestronglyMeasurable, ?_⟩
  have h : Integrable fun x : ℝ => x ^ 2 * Real.exp (-b.re * x ^ 2) := by
    simpa using integrable_rpow_mul_exp_neg_mul_sq hb (s := 2) (by norm_num)
  have := h.hasFiniteIntegral
  rw [← hasFiniteIntegral_norm_iff] at this ⊢
  convert this using 2 with x
  rw [norm_mul, norm_mul, norm_cexp_neg_mul_sq b, norm_pow, norm_real]
  simp [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le, sq_abs]

theorem integral_mul_cexp_neg_mul_sq_eq_zero (b : ℂ) :
    ∫ x : ℝ, (x : ℂ) * cexp (-b * (x : ℂ) ^ 2) = 0 := by
  have h := integral_neg_eq_self (fun x : ℝ => (x : ℂ) * cexp (-b * (x : ℂ) ^ 2)) volume
  simp only [ofReal_neg, neg_sq, neg_mul] at h
  rw [integral_neg] at h
  have : (2 : ℂ) * ∫ x : ℝ, (x : ℂ) * cexp (-(b * (x : ℂ) ^ 2)) = 0 := by
    rw [two_mul]; nth_rewrite 1 [← h]; ring
  simpa [neg_mul] using this

theorem integral_sq_mul_cexp_neg_mul_sq {b : ℂ} (hb : 0 < b.re) :
    ∫ x : ℝ, (x : ℂ) ^ 2 * cexp (-b * (x : ℂ) ^ 2) = (2 * b)⁻¹ * (π / b) ^ (1 / 2 : ℂ) := by
  have hb0 : b ≠ 0 := by intro h; rw [h] at hb; simp at hb
  have hu : ∀ x : ℝ, HasDerivAt (fun x : ℝ => (x : ℂ)) 1 x := fun x =>
    (hasDerivAt_id (x : ℂ)).comp_ofReal
  have hv : ∀ x : ℝ, HasDerivAt (fun x : ℝ => -(2 * b)⁻¹ * cexp (-b * (x : ℂ) ^ 2))
      ((x : ℂ) * cexp (-b * (x : ℂ) ^ 2)) x := by
    intro x
    have := ((((hasDerivAt_pow 2 (x : ℂ)).const_mul (-b)).cexp).const_mul
      (-(2 * b)⁻¹)).comp_ofReal
    convert this using 1
    field_simp
    push_cast
    ring
  have key := integral_mul_deriv_eq_deriv_mul_of_integrable hu hv
    (by
      have := integrable_sq_mul_cexp_neg_mul_sq hb
      refine this.congr (ae_of_all _ fun x => ?_)
      simp only [Pi.mul_apply]; ring)
    (by
      have := (integrable_cexp_neg_mul_sq hb).const_mul (-(2 * b)⁻¹)
      refine this.congr (ae_of_all _ fun x => ?_)
      simp only [Pi.mul_apply, one_mul])
    (by
      have := (integrable_mul_cexp_neg_mul_sq hb).const_mul (-(2 * b)⁻¹)
      refine this.congr (ae_of_all _ fun x => ?_)
      simp only [Pi.mul_apply]; ring)
  have e1 : ∫ x : ℝ, (x : ℂ) ^ 2 * cexp (-b * (x : ℂ) ^ 2) =
      ∫ x : ℝ, (x : ℂ) * ((x : ℂ) * cexp (-b * (x : ℂ) ^ 2)) := by
    congr 1; funext x; ring
  rw [e1, key]
  simp only [one_mul]
  rw [integral_const_mul, integral_gaussian_complex hb]
  ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def qf (A : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ := x ⬝ᵥ (A *ᵥ x)

def modeB (a ε l : ℝ) : ℂ := ((ε : ℂ) - ((a * l : ℝ) : ℂ) * I) / 2

theorem modeB_re (a ε l : ℝ) : (modeB a ε l).re = ε / 2 := by
  simp [modeB]

def fresnelWeight (A : Matrix ι ι ℝ) (a ε : ℝ) (x : ι → ℝ) : ℂ :=
  cexp (((a : ℂ) * I / 2) * ((qf A x : ℝ) : ℂ) - ((ε : ℂ) / 2) * ((x ⬝ᵥ x : ℝ) : ℂ))

def gaussZ (A : Matrix ι ι ℝ) (a ε : ℝ) : ℂ := ∫ x, fresnelWeight A a ε x

def gaussMoment (A : Matrix ι ι ℝ) (a ε : ℝ) (i j : ι) : ℂ :=
  ∫ x, ((x i * x j : ℝ) : ℂ) * fresnelWeight A a ε x

def gaussTwoPoint (A : Matrix ι ι ℝ) (a ε : ℝ) (i j : ι) : ℂ :=
  gaussMoment A a ε i j / gaussZ A a ε

theorem fresnelWeight_diagonal (l : ι → ℝ) (a ε : ℝ) (y : ι → ℝ) :
    fresnelWeight (diagonal l) a ε y = ∏ k, cexp (-modeB a ε (l k) * (y k : ℂ) ^ 2) := by
  rw [← Complex.exp_sum, fresnelWeight]
  congr 1
  simp only [qf, mulVec_diagonal, dotProduct, modeB]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

theorem modeB_pos {a ε : ℝ} (hε : 0 < ε) (l : ℝ) : 0 < (modeB a ε l).re := by
  rw [modeB_re]; linarith

theorem gaussZ_diagonal (l : ι → ℝ) (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    gaussZ (diagonal l) a ε = ∏ k, ((π : ℂ) / modeB a ε (l k)) ^ (1 / 2 : ℂ) := by
  simp only [gaussZ, fresnelWeight_diagonal]
  rw [integral_fintype_prod_volume_eq_prod
    (fun k (t : ℝ) => cexp (-modeB a ε (l k) * (t : ℂ) ^ 2))]
  refine Finset.prod_congr rfl fun k _ => ?_
  exact integral_gaussian_complex (modeB_pos hε _)

theorem modeB_ne_zero {a ε : ℝ} (hε : 0 < ε) (l : ℝ) : modeB a ε l ≠ 0 := by
  intro h; have := modeB_pos (a := a) hε l; rw [h] at this; simp at this

theorem gaussZ_diagonal_ne_zero (l : ι → ℝ) (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    gaussZ (diagonal l) a ε ≠ 0 := by
  rw [gaussZ_diagonal l a hε, Finset.prod_ne_zero_iff]
  intro k _
  rw [Ne, Complex.cpow_eq_zero_iff]
  rintro ⟨h, -⟩
  exact div_ne_zero (by exact_mod_cast Real.pi_ne_zero) (modeB_ne_zero hε _) h

def momFactor (l : ι → ℝ) (a ε : ℝ) (i j k : ι) (t : ℝ) : ℂ :=
  ((if k = i then (t : ℂ) else 1) * (if k = j then (t : ℂ) else 1)) *
    cexp (-modeB a ε (l k) * (t : ℂ) ^ 2)

theorem prod_momFactor (l : ι → ℝ) (a ε : ℝ) (i j : ι) (y : ι → ℝ) :
    ∏ k, momFactor l a ε i j k (y k) =
      ((y i * y j : ℝ) : ℂ) * fresnelWeight (diagonal l) a ε y := by
  rw [fresnelWeight_diagonal]
  simp only [momFactor, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, if_true]
  push_cast; ring

theorem integrable_momFactor (l : ι → ℝ) (a : ℝ) {ε : ℝ} (hε : 0 < ε) (i j k : ι) :
    Integrable (momFactor l a ε i j k) := by
  have hb := modeB_pos (a := a) hε (l k)
  unfold momFactor
  by_cases hi : k = i <;> by_cases hj : k = j
  · simp only [if_pos hi, if_pos hj]
    refine (integrable_sq_mul_cexp_neg_mul_sq hb).congr (ae_of_all _ fun t => ?_)
    simp only; ring
  · simp only [if_pos hi, if_neg hj]
    refine (integrable_mul_cexp_neg_mul_sq hb).congr (ae_of_all _ fun t => ?_)
    simp only; ring
  · simp only [if_neg hi, if_pos hj]
    refine (integrable_mul_cexp_neg_mul_sq hb).congr (ae_of_all _ fun t => ?_)
    simp only; ring
  · simp only [if_neg hi, if_neg hj]
    refine (integrable_cexp_neg_mul_sq hb).congr (ae_of_all _ fun t => ?_)
    simp only; ring

theorem gaussMoment_diagonal (l : ι → ℝ) (a : ℝ) {ε : ℝ} (hε : 0 < ε) (i j : ι) :
    gaussMoment (diagonal l) a ε i j =
      (if i = j then (2 * modeB a ε (l i))⁻¹ else 0) * gaussZ (diagonal l) a ε := by
  have e : gaussMoment (diagonal l) a ε i j = ∏ k, ∫ t, momFactor l a ε i j k t := by
    rw [← integral_fintype_prod_volume_eq_prod]
    unfold gaussMoment
    congr 1; funext y; rw [prod_momFactor]
  rw [e, gaussZ_diagonal l a hε]
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl]
    have hk : ∀ k, ∫ t, momFactor l a ε i i k t =
        (if k = i then (2 * modeB a ε (l k))⁻¹ else 1) *
          ((π : ℂ) / modeB a ε (l k)) ^ (1 / 2 : ℂ) := by
      intro k
      unfold momFactor
      by_cases hk : k = i
      · simp only [hk, if_true]
        rw [← integral_sq_mul_cexp_neg_mul_sq (modeB_pos hε _)]
        congr 1; funext t; ring
      · simp only [hk, if_false, one_mul]
        exact integral_gaussian_complex (modeB_pos hε _)
    simp only [hk, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, if_true]
  · rw [if_neg hij, zero_mul]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    unfold momFactor
    simp only [if_true, if_false, hij, mul_one]
    exact integral_mul_cexp_neg_mul_sq_eq_zero _

structure OrthoDiag (A U : Matrix ι ι ℝ) (l : ι → ℝ) : Prop where
  orth : Uᵀ * U = 1
  diag : Uᵀ * A * U = diagonal l

theorem OrthoDiag.orth' {A U : Matrix ι ι ℝ} {l : ι → ℝ} (h : OrthoDiag A U l) : U * Uᵀ = 1 :=
  Matrix.mul_eq_one_comm.mp h.orth

theorem OrthoDiag.eq {A U : Matrix ι ι ℝ} {l : ι → ℝ} (h : OrthoDiag A U l) :
    A = U * diagonal l * Uᵀ := by
  rw [← h.diag, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h.orth', Matrix.one_mul,
    Matrix.mul_assoc, h.orth', Matrix.mul_one]

theorem exists_orthoDiag {A : Matrix ι ι ℝ} (hA : Aᵀ = A) : ∃ U l, OrthoDiag A U l := by
  have hH : A.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hA]
  set U : Matrix ι ι ℝ := (hH.eigenvectorUnitary : Matrix ι ι ℝ)
  have hstar : star U = Uᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hu : star U * U = 1 := Matrix.UnitaryGroup.star_mul_self hH.eigenvectorUnitary
  refine ⟨U, hH.eigenvalues, ⟨by rw [← hstar]; exact hu, ?_⟩⟩
  have hs := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hs
  have hU' : U * star U = 1 := Matrix.mul_eq_one_comm.mp hu
  have hdiag : (diagonal (RCLike.ofReal ∘ hH.eigenvalues) : Matrix ι ι ℝ) =
      diagonal hH.eigenvalues := by
    congr 1
  calc Uᵀ * A * U = star U * (U * diagonal (RCLike.ofReal ∘ hH.eigenvalues) * star U) * U := by
        rw [← hstar]; congr 2
    _ = diagonal hH.eigenvalues := by
        rw [hdiag]
        simp only [← Matrix.mul_assoc]
        rw [hu, Matrix.one_mul, Matrix.mul_assoc, hu, Matrix.mul_one]

theorem orth_det_ne_zero {U : Matrix ι ι ℝ} (hU : Uᵀ * U = 1) : |U.det| = 1 := by
  have h := congrArg Matrix.det hU
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  have : U.det ^ 2 = 1 := by rw [sq]; exact h
  rcases sq_eq_one_iff.mp this with h1 | h1 <;> simp [h1]

def orthEquiv {U : Matrix ι ι ℝ} (hU : Uᵀ * U = 1) : (ι → ℝ) ≃ᵐ (ι → ℝ) where
  toFun y := U *ᵥ y
  invFun x := Uᵀ *ᵥ x
  left_inv y := by simp only [mulVec_mulVec, hU, one_mulVec]
  right_inv x := by
    show U *ᵥ (Uᵀ *ᵥ x) = x
    rw [mulVec_mulVec, Matrix.mul_eq_one_comm.mp hU, one_mulVec]
  measurable_toFun := (continuous_const.matrix_mulVec continuous_id).measurable
  measurable_invFun := (continuous_const.matrix_mulVec continuous_id).measurable

theorem measurePreserving_orth {U : Matrix ι ι ℝ} (hU : Uᵀ * U = 1) :
    MeasurePreserving (orthEquiv hU) volume volume := by
  have habs := orth_det_ne_zero hU
  have hdet : U.det ≠ 0 := by intro h; rw [h, abs_zero] at habs; exact zero_ne_one habs
  refine ⟨(orthEquiv hU).measurable, ?_⟩
  have hmap := Real.map_matrix_volume_pi_eq_smul_volume_pi hdet
  have hf : (⇑(orthEquiv hU) : (ι → ℝ) → (ι → ℝ)) = ⇑(Matrix.toLin' U) := by
    funext y; rfl
  rw [hf, hmap, abs_inv, habs, inv_one, ENNReal.ofReal_one, one_smul]

theorem integral_orth_comp {U : Matrix ι ι ℝ} (hU : Uᵀ * U = 1) (f : (ι → ℝ) → ℂ) :
    ∫ y, f (U *ᵥ y) = ∫ x, f x :=
  (measurePreserving_orth hU).integral_comp' f

theorem dot_mulVec_orth (U : Matrix ι ι ℝ) (y w : ι → ℝ) :
    (U *ᵥ y) ⬝ᵥ w = y ⬝ᵥ (Uᵀ *ᵥ w) := by
  rw [dotProduct_comm, dotProduct_mulVec, mulVec_transpose, dotProduct_comm]

theorem fresnelWeight_comp {A U : Matrix ι ι ℝ} {l : ι → ℝ} (h : OrthoDiag A U l)
    (a ε : ℝ) (y : ι → ℝ) :
    fresnelWeight A a ε (U *ᵥ y) = fresnelWeight (diagonal l) a ε y := by
  unfold fresnelWeight qf
  rw [dot_mulVec_orth, dot_mulVec_orth, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, h.orth,
    one_mulVec, h.diag]

theorem gaussZ_orth {A U : Matrix ι ι ℝ} {l : ι → ℝ} (h : OrthoDiag A U l) (a ε : ℝ) :
    gaussZ A a ε = gaussZ (diagonal l) a ε := by
  unfold gaussZ
  rw [← integral_orth_comp h.orth]
  simp only [fresnelWeight_comp h]

theorem integrable_diag_moment (l : ι → ℝ) (a : ℝ) {ε : ℝ} (hε : 0 < ε) (i j : ι) :
    Integrable fun y : ι → ℝ => ((y i * y j : ℝ) : ℂ) * fresnelWeight (diagonal l) a ε y := by
  have := Integrable.fintype_prod (f := fun k => momFactor l a ε i j k)
    (μ := fun _ => (volume : Measure ℝ)) (fun k => integrable_momFactor l a hε i j k)
  refine this.congr (ae_of_all _ fun y => ?_)
  exact prod_momFactor l a ε i j y

theorem gaussMoment_orth {A U : Matrix ι ι ℝ} {l : ι → ℝ} (h : OrthoDiag A U l) (a : ℝ)
    {ε : ℝ} (hε : 0 < ε) (i j : ι) :
    gaussMoment A a ε i j =
      (∑ k, ((U i k * U j k : ℝ) : ℂ) * (2 * modeB a ε (l k))⁻¹) * gaussZ (diagonal l) a ε := by
  unfold gaussMoment
  rw [← integral_orth_comp h.orth]
  simp only [fresnelWeight_comp h]
  have e : ∀ y : ι → ℝ, (((U *ᵥ y) i * (U *ᵥ y) j : ℝ) : ℂ) * fresnelWeight (diagonal l) a ε y =
      ∑ k, ∑ m, ((U i k * U j m : ℝ) : ℂ) *
        (((y k * y m : ℝ) : ℂ) * fresnelWeight (diagonal l) a ε y) := by
    intro y
    simp only [mulVec, dotProduct, Finset.sum_mul_sum]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  simp only [e]
  rw [integral_finset_sum _ (fun k _ => integrable_finset_sum _ (fun m _ =>
    (integrable_diag_moment l a hε k m).const_mul _))]
  have e3 : ∀ k, ∫ y, ∑ m, ((U i k * U j m : ℝ) : ℂ) *
      (((y k * y m : ℝ) : ℂ) * fresnelWeight (diagonal l) a ε y) =
      ∑ m, ((U i k * U j m : ℝ) : ℂ) * gaussMoment (diagonal l) a ε k m := by
    intro k
    rw [integral_finset_sum _ (fun m _ => (integrable_diag_moment l a hε k m).const_mul _)]
    simp only [integral_const_mul]
    rfl
  simp only [e3]
  simp only [gaussMoment_diagonal l a hε]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single k (fun m _ hm => by rw [if_neg (Ne.symm hm)]; simp)
    (by simp)]
  rw [if_pos rfl]; ring

theorem gaussTwoPoint_orth {A U : Matrix ι ι ℝ} {l : ι → ℝ} (h : OrthoDiag A U l) (a : ℝ)
    {ε : ℝ} (hε : 0 < ε) (i j : ι) :
    gaussTwoPoint A a ε i j = ∑ k, ((U i k * U j k : ℝ) : ℂ) * (2 * modeB a ε (l k))⁻¹ := by
  unfold gaussTwoPoint
  rw [gaussMoment_orth h a hε, gaussZ_orth h, mul_div_assoc,
    div_self (gaussZ_diagonal_ne_zero l a hε), mul_one]

def regMat (A : Matrix ι ι ℝ) (a ε : ℝ) : Matrix ι ι ℂ :=
  (ε : ℂ) • (1 : Matrix ι ι ℂ) - ((a : ℂ) * I) • A.map (fun x : ℝ => (x : ℂ))

theorem two_modeB (a ε l : ℝ) : 2 * modeB a ε l = (ε : ℂ) - ((a * l : ℝ) : ℂ) * I := by
  unfold modeB; ring

theorem map_ofReal_mul (M N : Matrix ι ι ℝ) :
    (M * N).map (fun x : ℝ => (x : ℂ)) = M.map (fun x : ℝ => (x : ℂ)) * N.map (fun x : ℝ => (x : ℂ)) :=
  Matrix.map_mul (f := Complex.ofRealHom)

theorem OrthoDiag.mapC {A U : Matrix ι ι ℝ} {l : ι → ℝ} (h : OrthoDiag A U l) :
    (U.map (fun x : ℝ => (x : ℂ)))ᵀ * U.map (fun x : ℝ => (x : ℂ)) = 1 ∧
    U.map (fun x : ℝ => (x : ℂ)) * (U.map (fun x : ℝ => (x : ℂ)))ᵀ = 1 ∧
    A.map (fun x : ℝ => (x : ℂ)) = U.map (fun x : ℝ => (x : ℂ)) *
      diagonal (fun k => (l k : ℂ)) * (U.map (fun x : ℝ => (x : ℂ)))ᵀ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← Matrix.transpose_map, ← map_ofReal_mul, h.orth, Matrix.map_one _ (by simp) (by simp)]
  · rw [← Matrix.transpose_map, ← map_ofReal_mul, h.orth', Matrix.map_one _ (by simp) (by simp)]
  · conv_lhs => rw [h.eq]
    rw [map_ofReal_mul, map_ofReal_mul, Matrix.transpose_map, Matrix.diagonal_map (by simp)]

theorem regMat_orth {A U : Matrix ι ι ℝ} {l : ι → ℝ} (h : OrthoDiag A U l) (a ε : ℝ) :
    regMat A a ε = U.map (fun x : ℝ => (x : ℂ)) * diagonal (fun k => 2 * modeB a ε (l k)) *
      (U.map (fun x : ℝ => (x : ℂ)))ᵀ := by
  obtain ⟨_, h2, h3⟩ := h.mapC
  set Uc := U.map (fun x : ℝ => (x : ℂ))
  have hd : diagonal (fun k => 2 * modeB a ε (l k)) =
      (ε : ℂ) • (1 : Matrix ι ι ℂ) - ((a : ℂ) * I) • diagonal (fun k => (l k : ℂ)) := by
    ext p q
    by_cases hpq : p = q
    · subst hpq; simp [two_modeB]; ring
    · simp [hpq]
  rw [regMat, h3, hd, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, h2, Matrix.mul_smul, Matrix.smul_mul]

theorem gaussTwoPoint_eq_regInv {A : Matrix ι ι ℝ} (hA : Aᵀ = A) (a : ℝ) {ε : ℝ} (hε : 0 < ε)
    (i j : ι) : gaussTwoPoint A a ε i j = (regMat A a ε)⁻¹ i j := by
  obtain ⟨U, l, h⟩ := exists_orthoDiag hA
  obtain ⟨h1, h2, _⟩ := h.mapC
  set Uc := U.map (fun x : ℝ => (x : ℂ))
  set G := Uc * diagonal (fun k => (2 * modeB a ε (l k))⁻¹) * Ucᵀ
  have hRG : regMat A a ε * G = 1 := by
    rw [regMat_orth h, show G = Uc * diagonal (fun k => (2 * modeB a ε (l k))⁻¹) * Ucᵀ from rfl]
    have : Uc * diagonal (fun k => 2 * modeB a ε (l k)) * Ucᵀ *
        (Uc * diagonal (fun k => (2 * modeB a ε (l k))⁻¹) * Ucᵀ) =
        Uc * (diagonal (fun k => 2 * modeB a ε (l k)) * (Ucᵀ * Uc) *
          diagonal (fun k => (2 * modeB a ε (l k))⁻¹)) * Ucᵀ := by
      simp only [Matrix.mul_assoc]
    rw [this, h1, Matrix.mul_one, diagonal_mul_diagonal]
    have hd : (fun k => 2 * modeB a ε (l k) * (2 * modeB a ε (l k))⁻¹) = fun _ => (1 : ℂ) :=
      funext fun k => mul_inv_cancel₀ (mul_ne_zero two_ne_zero (modeB_ne_zero hε _))
    rw [hd, diagonal_one, Matrix.mul_one, h2]
  rw [Matrix.inv_eq_right_inv hRG, gaussTwoPoint_orth h a hε]
  simp only [G, Uc, Matrix.mul_apply, diagonal, Matrix.of_apply, Matrix.transpose_apply,
    Matrix.map_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single k (fun m _ hm => by simp [hm, Ne.symm hm]) (by simp)]
  simp only [if_true]
  push_cast; ring

theorem OrthoDiag.det_eq {A U : Matrix ι ι ℝ} {l : ι → ℝ} (h : OrthoDiag A U l) :
    A.det = ∏ k, l k := by
  have := congrArg Matrix.det h.diag
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, det_diagonal] at this
  have hU := congrArg Matrix.det h.orth
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hU
  rw [← this]
  linear_combination (-A.det) * hU

theorem OrthoDiag.l_ne_zero {A U : Matrix ι ι ℝ} {l : ι → ℝ} (h : OrthoDiag A U l)
    (hdet : A.det ≠ 0) (k : ι) : l k ≠ 0 := by
  rw [h.det_eq, Finset.prod_ne_zero_iff] at hdet
  exact hdet k (Finset.mem_univ k)

theorem OrthoDiag.inv_eq {A U : Matrix ι ι ℝ} {l : ι → ℝ} (h : OrthoDiag A U l)
    (hdet : A.det ≠ 0) : A⁻¹ = U * diagonal (fun k => (l k)⁻¹) * Uᵀ := by
  apply Matrix.inv_eq_right_inv
  conv_lhs => rw [h.eq]
  have : U * diagonal l * Uᵀ * (U * diagonal (fun k => (l k)⁻¹) * Uᵀ) =
      U * (diagonal l * (Uᵀ * U) * diagonal (fun k => (l k)⁻¹)) * Uᵀ := by
    simp only [Matrix.mul_assoc]
  rw [this, h.orth, Matrix.mul_one, diagonal_mul_diagonal]
  have hd : (fun k => l k * (l k)⁻¹) = fun _ => (1 : ℝ) :=
    funext fun k => mul_inv_cancel₀ (h.l_ne_zero hdet k)
  rw [hd, diagonal_one, Matrix.mul_one, h.orth']

theorem continuous_modeB (a l : ℝ) : Continuous fun ε : ℝ => modeB a ε l := by
  unfold modeB; fun_prop

theorem modeB_zero_ne {a l : ℝ} (ha : a ≠ 0) (hl : l ≠ 0) : modeB a 0 l ≠ 0 := by
  unfold modeB
  have : ((a * l : ℝ) : ℂ) ≠ 0 := by exact_mod_cast mul_ne_zero ha hl
  simp only [ofReal_zero, zero_sub, ne_eq, div_eq_zero_iff, neg_eq_zero, mul_eq_zero, I_ne_zero,
    or_false, OfNat.ofNat_ne_zero]
  exact_mod_cast mul_ne_zero ha hl

theorem tendsto_gaussTwoPoint {A : Matrix ι ι ℝ} (hA : Aᵀ = A) (hdet : A.det ≠ 0) {a : ℝ}
    (ha : a ≠ 0) (i j : ι) :
    Tendsto (fun ε => gaussTwoPoint A a ε i j) (𝓝[>] 0) (𝓝 (I / a * ((A⁻¹ i j : ℝ) : ℂ))) := by
  obtain ⟨U, l, h⟩ := exists_orthoDiag hA
  have hne : ∀ k (ε : ℝ), 2 * modeB a ε (l k) ≠ 0 := by
    intro k ε h0
    rw [two_modeB] at h0
    have := congrArg Complex.im h0
    simp only [sub_im, ofReal_im, mul_im, ofReal_re, I_re, mul_zero, I_im, mul_one, zero_add,
      zero_sub, zero_im, neg_eq_zero, add_zero] at this
    exact mul_ne_zero ha (h.l_ne_zero hdet k) this
  set F : ℝ → ℂ := fun ε => ∑ k, ((U i k * U j k : ℝ) : ℂ) * (2 * modeB a ε (l k))⁻¹ with hFdef
  have hF : Continuous F := by
    refine continuous_finset_sum _ fun k _ => continuous_const.mul ?_
    exact (continuous_const.mul (continuous_modeB a (l k))).inv₀ (fun ε => hne k ε)
  have hT : Tendsto F (𝓝[>] 0) (𝓝 (F 0)) := hF.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hEq : ∀ᶠ ε in 𝓝[>] (0 : ℝ), F ε = gaussTwoPoint A a ε i j :=
    eventually_nhdsWithin_of_forall fun ε hε => (gaussTwoPoint_orth h a hε i j).symm
  have hval : F 0 = I / a * ((A⁻¹ i j : ℝ) : ℂ) := by
    rw [h.inv_eq hdet]
    simp only [hFdef, Matrix.mul_apply, diagonal, Matrix.of_apply, Matrix.transpose_apply]
    have e : ∀ k, ∑ m, U i m * (if m = k then (l m)⁻¹ else 0) = U i k * (l k)⁻¹ := by
      intro k
      rw [Finset.sum_eq_single k (fun m _ hm => by simp [hm]) (by simp)]
      simp
    simp only [e]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [two_modeB]
    have hl : (l k : ℂ) ≠ 0 := by exact_mod_cast h.l_ne_zero hdet k
    have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
    push_cast
    field_simp
    ring_nf
    rw [I_sq]
    ring
  rw [← hval]
  exact hT.congr' hEq

def fresnelSign (t : ℝ) : ℝ := if 0 < t then 1 else -1

theorem arg_I_mul_real {t : ℝ} (ht : t ≠ 0) : arg (I * (t : ℂ)) = π / 2 * fresnelSign t := by
  unfold fresnelSign
  rcases lt_or_gt_of_ne ht with h | h
  · rw [if_neg (not_lt.mpr h.le)]
    have : I * (t : ℂ) = ((-t : ℝ) : ℂ) * (-I) := by push_cast; ring
    rw [this, arg_real_mul _ (by linarith), arg_neg_I]; ring
  · rw [if_pos h, mul_comm, arg_real_mul _ h, arg_I]; ring

theorem halfpow_I_mul {t : ℝ} (ht : t ≠ 0) :
    (I * (t : ℂ)) ^ (1 / 2 : ℂ) =
      ((Real.sqrt |t| : ℝ) : ℂ) * cexp (I * ((π / 4 * fresnelSign t : ℝ) : ℂ)) := by
  have hne : I * (t : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (by exact_mod_cast ht)
  rw [cpow_def_of_ne_zero hne]
  have hlog : Complex.log (I * t) = ((Real.log |t| : ℝ) : ℂ) + ((π / 2 * fresnelSign t : ℝ) : ℂ) * I := by
    apply Complex.ext
    · rw [Complex.log_re]
      simp [norm_mul, Real.norm_eq_abs]
    · rw [Complex.log_im, arg_I_mul_real ht]
      simp
  rw [hlog]
  rw [show (((Real.log |t| : ℝ) : ℂ) + ((π / 2 * fresnelSign t : ℝ) : ℂ) * I) * (1 / 2) =
      ((Real.log |t| / 2 : ℝ) : ℂ) + I * ((π / 4 * fresnelSign t : ℝ) : ℂ) by push_cast; ring]
  rw [Complex.exp_add, ← Complex.ofReal_exp]
  congr 2
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (abs_pos.mpr ht)]
  ring_nf

theorem pi_div_modeB_zero {a l : ℝ} (ha : a ≠ 0) (hl : l ≠ 0) :
    (π : ℂ) / modeB a 0 l = I * ((2 * π / (a * l) : ℝ) : ℂ) := by
  unfold modeB
  have hal : ((a * l : ℝ) : ℂ) ≠ 0 := by exact_mod_cast mul_ne_zero ha hl
  set x : ℂ := ((a * l : ℝ) : ℂ) with hx
  have hden : (((0:ℝ) : ℂ) - x * I) / 2 ≠ 0 := by
    rw [ofReal_zero, zero_sub, neg_div]
    exact neg_ne_zero.mpr (div_ne_zero (mul_ne_zero hal I_ne_zero) two_ne_zero)
  rw [div_eq_iff hden]
  rw [show (((2 * π / (a * l)) : ℝ) : ℂ) = 2 * π / x by rw [hx]; push_cast; ring]
  rw [ofReal_zero, show I * (2 * π / x) * ((0 - x * I) / 2) = -(I * I) * π * (x / x) by ring,
    div_self hal, I_mul_I]
  ring

def fresnelFactor (a l : ℝ) : ℂ :=
  ((Real.sqrt (2 * π / |a * l|) : ℝ) : ℂ) * cexp (I * ((π / 4 * fresnelSign (a * l) : ℝ) : ℂ))

def fresnelZ0 (a : ℝ) (l : ι → ℝ) : ℂ := ∏ k, fresnelFactor a (l k)

theorem fresnelSign_div {a l : ℝ} (ha : a ≠ 0) (hl : l ≠ 0) :
    fresnelSign (2 * π / (a * l)) = fresnelSign (a * l) := by
  unfold fresnelSign
  have hal : a * l ≠ 0 := mul_ne_zero ha hl
  by_cases h : 0 < a * l
  · rw [if_pos h, if_pos (div_pos (by positivity) h)]
  · have h' : a * l < 0 := lt_of_le_of_ne (not_lt.mp h) hal
    rw [if_neg h, if_neg (not_lt.mpr (div_nonpos_of_nonneg_of_nonpos (by positivity) h'.le))]

theorem halfpow_mode_zero {a l : ℝ} (ha : a ≠ 0) (hl : l ≠ 0) :
    ((π : ℂ) / modeB a 0 l) ^ (1 / 2 : ℂ) = fresnelFactor a l := by
  have hal : a * l ≠ 0 := mul_ne_zero ha hl
  rw [pi_div_modeB_zero ha hl, halfpow_I_mul (div_ne_zero (by positivity) hal), fresnelFactor,
    fresnelSign_div ha hl, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]

theorem tendsto_gaussZ {A U : Matrix ι ι ℝ} {l : ι → ℝ} (h : OrthoDiag A U l) (hdet : A.det ≠ 0)
    {a : ℝ} (ha : a ≠ 0) : Tendsto (gaussZ A a) (𝓝[>] 0) (𝓝 (fresnelZ0 a l)) := by
  have hEq : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∏ k, ((π : ℂ) / modeB a ε (l k)) ^ (1 / 2 : ℂ)) = gaussZ A a ε :=
    eventually_nhdsWithin_of_forall fun ε hε => by rw [gaussZ_orth h, gaussZ_diagonal l a hε]
  refine Tendsto.congr' hEq ?_
  unfold fresnelZ0
  refine tendsto_finset_prod _ fun k _ => ?_
  have hl := h.l_ne_zero hdet k
  rw [← halfpow_mode_zero ha hl]
  have h0 := modeB_zero_ne ha hl
  have hc : ContinuousAt (fun ε : ℝ => (π : ℂ) / modeB a ε (l k)) 0 :=
    (continuous_const.continuousAt).div (continuous_modeB a (l k)).continuousAt h0
  have hslit : (π : ℂ) / modeB a 0 (l k) ∈ slitPlane := by
    rw [pi_div_modeB_zero ha hl, mem_slitPlane_iff]
    right
    simp only [mul_im, I_re, ofReal_im, mul_zero, I_im, ofReal_re, one_mul, zero_add]
    exact div_ne_zero (by positivity) (mul_ne_zero ha hl)
  exact (ContinuousAt.comp (g := fun z : ℂ => z ^ (1 / 2 : ℂ))
    (f := fun ε : ℝ => (π : ℂ) / modeB a ε (l k)) (continuousAt_cpow_const hslit) hc).tendsto.mono_left
      nhdsWithin_le_nhds

theorem fresnelZ0_eq (a : ℝ) (l : ι → ℝ) :
    fresnelZ0 a l = ((∏ k, Real.sqrt (2 * π / |a * l k|) : ℝ) : ℂ) *
      cexp (I * ((π / 4 * ∑ k, fresnelSign (a * l k) : ℝ) : ℂ)) := by
  unfold fresnelZ0 fresnelFactor
  rw [Finset.prod_mul_distrib, ← Complex.exp_sum]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum]

theorem norm_fresnelZ0_sq {A U : Matrix ι ι ℝ} {l : ι → ℝ} (h : OrthoDiag A U l)
    {a : ℝ} (ha : a ≠ 0) :
    ‖fresnelZ0 a l‖ ^ 2 = (2 * π / |a|) ^ Fintype.card ι / |A.det| := by
  have hph : ‖cexp (I * ((π / 4 * ∑ k, fresnelSign (a * l k) : ℝ) : ℂ))‖ = 1 := by
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
  rw [fresnelZ0_eq, norm_mul, hph, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun k _ => Real.sqrt_nonneg _),
    ← Finset.prod_pow]
  have e : ∀ k, Real.sqrt (2 * π / |a * l k|) ^ 2 = (2 * π / |a|) / |l k| := by
    intro k
    rw [Real.sq_sqrt (by positivity), abs_mul]
    field_simp
  simp only [e]
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, h.det_eq, Finset.abs_prod]

theorem sum_fresnelSign_pos {a : ℝ} (ha : 0 < a) {l : ι → ℝ} (hl : ∀ k, l k ≠ 0) :
    ∑ k, fresnelSign (a * l k) =
      (Fintype.card ι : ℝ) - 2 * (Fintype.card {k // l k < 0} : ℝ) := by
  have e : ∀ k, fresnelSign (a * l k) = 1 - 2 * (if l k < 0 then 1 else 0) := by
    intro k
    unfold fresnelSign
    rcases lt_or_gt_of_ne (hl k) with h | h
    · rw [if_neg (by nlinarith), if_pos h]; ring
    · rw [if_pos (by positivity), if_neg (by linarith)]; ring
  simp only [e, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    ← Finset.mul_sum]
  rw [Fintype.card_subtype, Finset.sum_boole]

theorem det_regMat {A U : Matrix ι ι ℝ} {l : ι → ℝ} (h : OrthoDiag A U l) (a ε : ℝ) :
    (regMat A a ε).det = ∏ k, 2 * modeB a ε (l k) := by
  obtain ⟨h1, _, _⟩ := h.mapC
  rw [regMat_orth h, det_mul, det_mul, det_diagonal, det_transpose]
  have := congrArg Matrix.det h1
  rw [det_mul, det_transpose, det_one] at this
  linear_combination (∏ k, 2 * modeB a ε (l k)) * this

theorem norm_halfpow_sq (z : ℂ) : ‖z ^ (1 / 2 : ℂ)‖ ^ 2 = ‖z‖ := by
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_cpow_real,
    ← Real.sqrt_eq_rpow, Real.sq_sqrt (norm_nonneg _)]

theorem norm_gaussZ_sq {A : Matrix ι ι ℝ} (hA : Aᵀ = A) (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ‖gaussZ A a ε‖ ^ 2 = (2 * π) ^ Fintype.card ι / ‖(regMat A a ε).det‖ := by
  obtain ⟨U, l, h⟩ := exists_orthoDiag hA
  rw [gaussZ_orth h, gaussZ_diagonal l a hε, det_regMat h, norm_prod, norm_prod,
    ← Finset.prod_pow]
  have e : ∀ k, ‖((π : ℂ) / modeB a ε (l k)) ^ (1 / 2 : ℂ)‖ ^ 2 =
      2 * π / ‖2 * modeB a ε (l k)‖ := by
    intro k
    rw [norm_halfpow_sq, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, Complex.norm_two]
    have : 0 < ‖modeB a ε (l k)‖ := norm_pos_iff.2 (modeB_ne_zero hε _)
    field_simp
  simp only [e]
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ]

theorem hyps_satisfiable_one {a : ℝ} (ha : a ≠ 0) :
    (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ = 1 ∧ (1 : Matrix (Fin 1) (Fin 1) ℝ).det ≠ 0 ∧
      OrthoDiag (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 (fun _ => 1) ∧
      Tendsto (fun ε => gaussTwoPoint (1 : Matrix (Fin 1) (Fin 1) ℝ) a ε 0 0) (𝓝[>] 0)
        (𝓝 (I / a)) := by
  have hT : (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ = 1 := Matrix.transpose_one
  have hD : (1 : Matrix (Fin 1) (Fin 1) ℝ).det ≠ 0 := by rw [Matrix.det_one]; exact one_ne_zero
  refine ⟨hT, hD, ⟨by simp, by simp⟩, ?_⟩
  have := tendsto_gaussTwoPoint hT hD ha 0 0
  simpa using this

end

end Title1QuantumGaussian
end SevenGaps
end Gravity
end RecognitionPhysics
