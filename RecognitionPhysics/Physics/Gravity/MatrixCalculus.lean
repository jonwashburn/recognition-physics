import Mathlib

/-!
# Smooth calculus for real four-by-four matrices

Derivatives of the determinant, the inverse and the volume density along a
differentiable curve of matrices, together with the matching smoothness
statements for matrix fields on a normed space.

Matrix-valued derivatives use the elementwise norm, activated by
`open scoped Matrix.Norms.Elementwise`. A module that states a derivative or a
smoothness property of a matrix-valued map must open the same scope. All norms
on the sixteen-dimensional space of matrices are equivalent, so neither the
derivative of a curve nor the smoothness of a field depends on this choice.
The entrywise lemmas `hasDerivAt_matrix_iff` and `contDiffAt_matrix_iff` reduce
every such statement to real-valued functions, where no norm on matrices enters.

The smoothness order `n` ranges over `WithTop ℕ∞`. The order `∞` is smooth and
the order `ω` is analytic. Every smoothness lemma here holds at every order.

## Main results

* `hasDerivAt_det`: Jacobi's formula, `(det A)' = tr (adj A * A')`.
* `hasDerivAt_det_of_ne_zero`: `(det A)' = det A * tr (A⁻¹ * A')`.
* `hasDerivAt_matrix_inv`: `(A⁻¹)' = -A⁻¹ * A' * A⁻¹`.
* `hasDerivAt_sqrt_abs_det`: `(√|det A|)' = (1/2) * √|det A| * tr (A⁻¹ * A')`.
* `contDiffAt_det`, `contDiffAt_adjugate`, `contDiffAt_matrix_inv` and
  `contDiffAt_sqrt_abs_det`: these operations preserve smoothness.
-/

open scoped ContDiff Topology Matrix.Norms.Elementwise

namespace RecognitionPhysics.Physics.Gravity

/-- Real four-by-four matrices. -/
abbrev Mat4 := Matrix (Fin 4) (Fin 4) ℝ

/-! ## Entrywise characterizations -/

section Entrywise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {n : WithTop ℕ∞}

/-- A curve of matrices has derivative `B` exactly when every entry has derivative `B i j`. -/
theorem hasDerivAt_matrix_iff {A : ℝ → Mat4} {B : Mat4} {t₀ : ℝ} :
    HasDerivAt A B t₀ ↔ ∀ i j, HasDerivAt (fun t => A t i j) (B i j) t₀ := by
  have h : HasDerivAt A B t₀ ↔ ∀ i, HasDerivAt (fun t => A t i) (B i) t₀ := hasDerivAt_pi
  rw [h]
  exact forall_congr' fun i => hasDerivAt_pi

/-- Each entry of a differentiable curve of matrices is differentiable. -/
theorem hasDerivAt_matrix_apply {A : ℝ → Mat4} {B : Mat4} {t₀ : ℝ}
    (hA : HasDerivAt A B t₀) (i j : Fin 4) : HasDerivAt (fun t => A t i j) (B i j) t₀ :=
  hasDerivAt_matrix_iff.1 hA i j

/-- A curve of matrices is differentiable as soon as every entry is. -/
theorem hasDerivAt_of_matrix_apply {A : ℝ → Mat4} {B : Mat4} {t₀ : ℝ}
    (h : ∀ i j, HasDerivAt (fun t => A t i j) (B i j) t₀) : HasDerivAt A B t₀ :=
  hasDerivAt_matrix_iff.2 h

/-- A matrix field is `C^n` at a point exactly when every entry is. -/
theorem contDiffAt_matrix_iff {M : E → Mat4} {x₀ : E} :
    ContDiffAt ℝ n M x₀ ↔ ∀ i j, ContDiffAt ℝ n (fun x => M x i j) x₀ := by
  have h : ContDiffAt ℝ n M x₀ ↔ ∀ i, ContDiffAt ℝ n (fun x => M x i) x₀ := contDiffAt_pi
  rw [h]
  exact forall_congr' fun i => contDiffAt_pi

/-- Each entry of a `C^n` matrix field is `C^n`. -/
theorem contDiffAt_matrix_apply {M : E → Mat4} {x₀ : E}
    (hM : ContDiffAt ℝ n M x₀) (i j : Fin 4) : ContDiffAt ℝ n (fun x => M x i j) x₀ :=
  contDiffAt_matrix_iff.1 hM i j

/-- A matrix field is `C^n` at a point as soon as every entry is. -/
theorem contDiffAt_of_matrix_apply {M : E → Mat4} {x₀ : E}
    (h : ∀ i j, ContDiffAt ℝ n (fun x => M x i j) x₀) : ContDiffAt ℝ n M x₀ :=
  contDiffAt_matrix_iff.2 h

/-- A matrix field is `C^n` exactly when every entry is. -/
theorem contDiff_matrix_iff {M : E → Mat4} :
    ContDiff ℝ n M ↔ ∀ i j, ContDiff ℝ n (fun x => M x i j) := by
  simp only [contDiff_iff_contDiffAt, contDiffAt_matrix_iff]
  exact ⟨fun h i j x => h x i j, fun h x i j => h i j x⟩

/-- Each entry of a `C^n` matrix field is `C^n`. -/
theorem contDiff_matrix_apply {M : E → Mat4}
    (hM : ContDiff ℝ n M) (i j : Fin 4) : ContDiff ℝ n (fun x => M x i j) :=
  contDiff_matrix_iff.1 hM i j

/-- A matrix field is `C^n` as soon as every entry is. -/
theorem contDiff_of_matrix_apply {M : E → Mat4}
    (h : ∀ i j, ContDiff ℝ n (fun x => M x i j)) : ContDiff ℝ n M :=
  contDiff_matrix_iff.2 h

end Entrywise

/-! ## Jacobi's formula -/

section Jacobi

variable {A : ℝ → Mat4} {B : Mat4} {t₀ : ℝ}

/-- Leibniz expansion of a determinant with column `j` replaced by `b`. The replaced
column contributes the single factor `b (σ j)` to the term of each permutation `σ`. -/
theorem det_updateCol_eq_sum (M : Mat4) (j : Fin 4) (b : Fin 4 → ℝ) :
    (M.updateCol j b).det =
      ∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ((∏ i ∈ Finset.univ.erase j, M (σ i) i) * b (σ j)) := by
  rw [Matrix.det_apply']
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j), Matrix.updateCol_self]
  congr 2
  exact Finset.prod_congr rfl fun i hi => by
    rw [Matrix.updateCol_ne (Finset.ne_of_mem_erase hi)]

/-- Cofactor expansion of `tr (adj M * B)`: by Cramer's rule each diagonal entry is the
determinant of `M` with one column replaced by the matching column of `B`. -/
theorem trace_adjugate_mul (M B : Mat4) :
    (M.adjugate * B).trace = ∑ j, (M.updateCol j fun k => B k j).det := by
  rw [Matrix.trace]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec]
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

/-- **Jacobi's formula.** Along a differentiable curve of matrices the determinant has
derivative `tr (adj A * A')`. No invertibility is assumed. -/
theorem hasDerivAt_det (hA : HasDerivAt A B t₀) :
    HasDerivAt (fun t => (A t).det) ((A t₀).adjugate * B).trace t₀ := by
  have hentry := hasDerivAt_matrix_apply hA
  have hsum : HasDerivAt (fun t => (A t).det)
      (∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∑ j, (∏ i ∈ Finset.univ.erase j, A t₀ (σ i) i) • B (σ j) j) t₀ := by
    simp only [Matrix.det_apply']
    exact HasDerivAt.fun_sum fun σ _ =>
      (HasDerivAt.fun_finset_prod fun i _ => hentry (σ i) i).const_mul _
  refine hsum.congr_deriv ?_
  rw [trace_adjugate_mul]
  simp only [det_updateCol_eq_sum, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_comm

/-- For an invertible matrix the adjugate is the determinant times the inverse. -/
theorem adjugate_eq_det_smul_inv {M : Mat4} (h : M.det ≠ 0) : M.adjugate = M.det • M⁻¹ := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv, smul_smul, mul_inv_cancel₀ h, one_smul]

/-- **Jacobi's formula at an invertible matrix.** The determinant has logarithmic
derivative `tr (A⁻¹ * A')`. -/
theorem hasDerivAt_det_of_ne_zero (hdet : (A t₀).det ≠ 0) (hA : HasDerivAt A B t₀) :
    HasDerivAt (fun t => (A t).det) ((A t₀).det * ((A t₀)⁻¹ * B).trace) t₀ := by
  refine (hasDerivAt_det hA).congr_deriv ?_
  rw [adjugate_eq_det_smul_inv hdet, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

end Jacobi

/-! ## Products and inverses -/

section Inverse

variable {A : ℝ → Mat4} {B : Mat4} {t₀ : ℝ}

/-- The product rule for curves of matrices. -/
theorem hasDerivAt_matrix_mul {A C : ℝ → Mat4} {A' C' : Mat4} {t₀ : ℝ}
    (hA : HasDerivAt A A' t₀) (hC : HasDerivAt C C' t₀) :
    HasDerivAt (fun t => A t * C t) (A' * C t₀ + A t₀ * C') t₀ := by
  refine hasDerivAt_of_matrix_apply fun i k => ?_
  simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun j _ =>
    (hasDerivAt_matrix_apply hA i j).mul (hasDerivAt_matrix_apply hC j k)

/-- Replacing one row of a differentiable curve by a constant row gives a differentiable
curve, whose derivative has that row replaced by zero. -/
theorem hasDerivAt_updateRow (hA : HasDerivAt A B t₀) (j : Fin 4) (v : Fin 4 → ℝ) :
    HasDerivAt (fun t => (A t).updateRow j v) (B.updateRow j 0) t₀ := by
  refine hasDerivAt_of_matrix_apply fun i k => ?_
  simp only [Matrix.updateRow_apply]
  by_cases h : i = j
  · simpa only [if_pos h, Pi.zero_apply] using hasDerivAt_const t₀ (v k)
  · simpa only [if_neg h] using hasDerivAt_matrix_apply hA i k

/-- The adjugate of a differentiable curve is differentiable. Each entry is a cofactor,
which is a determinant with one row replaced, so Jacobi's formula applies to it. -/
theorem hasDerivAt_adjugate (hA : HasDerivAt A B t₀) :
    HasDerivAt (fun t => (A t).adjugate)
      (Matrix.of fun i j =>
        (((A t₀).updateRow j (Pi.single i 1)).adjugate * B.updateRow j 0).trace) t₀ :=
  hasDerivAt_of_matrix_apply fun i j => by
    simpa only [Matrix.adjugate_apply, Matrix.of_apply] using
      hasDerivAt_det (hasDerivAt_updateRow hA j (Pi.single i 1))

/-- The inverse of a differentiable curve is differentiable wherever the determinant
is nonzero. This is Cramer's rule `A⁻¹ = (det A)⁻¹ • adj A`. -/
theorem differentiableAt_matrix_inv (hdet : (A t₀).det ≠ 0) (hA : DifferentiableAt ℝ A t₀) :
    DifferentiableAt ℝ (fun t => (A t)⁻¹) t₀ := by
  have h := ((hasDerivAt_det hA.hasDerivAt).inv hdet).smul (hasDerivAt_adjugate hA.hasDerivAt)
  simp only [Matrix.inv_def, Ring.inverse_eq_inv]
  exact h.differentiableAt

/-- **Derivative of the inverse.** `(A⁻¹)' = -A⁻¹ * A' * A⁻¹`, obtained by
differentiating `A * A⁻¹ = 1`, which holds in a neighbourhood of `t₀`. -/
theorem hasDerivAt_matrix_inv (hdet : (A t₀).det ≠ 0) (hA : HasDerivAt A B t₀) :
    HasDerivAt (fun t => (A t)⁻¹) (-(A t₀)⁻¹ * B * (A t₀)⁻¹) t₀ := by
  have hu : IsUnit (A t₀).det := isUnit_iff_ne_zero.mpr hdet
  have hD := (differentiableAt_matrix_inv hdet hA.differentiableAt).hasDerivAt
  have hev : (fun _ : ℝ => (1 : Mat4)) =ᶠ[𝓝 t₀] fun t => A t * (A t)⁻¹ := by
    filter_upwards [(hasDerivAt_det hA).continuousAt.eventually_ne hdet] with t ht
    exact (Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ht)).symm
  have hzero : B * (A t₀)⁻¹ + A t₀ * deriv (fun t => (A t)⁻¹) t₀ = 0 :=
    ((hasDerivAt_matrix_mul hA hD).congr_of_eventuallyEq hev).unique (hasDerivAt_const t₀ 1)
  have h1 : A t₀ * deriv (fun t => (A t)⁻¹) t₀ = -(B * (A t₀)⁻¹) :=
    eq_neg_of_add_eq_zero_right hzero
  refine hD.congr_deriv ?_
  calc deriv (fun t => (A t)⁻¹) t₀
      = (A t₀)⁻¹ * (A t₀ * deriv (fun t => (A t)⁻¹) t₀) :=
        (Matrix.nonsing_inv_mul_cancel_left _ _ hu).symm
    _ = -(A t₀)⁻¹ * B * (A t₀)⁻¹ := by
        rw [h1, Matrix.mul_neg, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_assoc]

end Inverse

/-! ## The volume density -/

section Volume

variable {A : ℝ → Mat4} {B : Mat4} {t₀ : ℝ}

/-- Derivative of `|det A|` at an invertible matrix. The sign of the determinant is
constant near `t₀`. -/
theorem hasDerivAt_abs_det (hdet : (A t₀).det ≠ 0) (hA : HasDerivAt A B t₀) :
    HasDerivAt (fun t => |(A t).det|) (|(A t₀).det| * ((A t₀)⁻¹ * B).trace) t₀ := by
  have hd := hasDerivAt_det_of_ne_zero hdet hA
  rcases lt_or_gt_of_ne hdet with hneg | hpos
  · have hev : (fun t => |(A t).det|) =ᶠ[𝓝 t₀] fun t => -(A t).det := by
      filter_upwards [hd.continuousAt.eventually_lt continuousAt_const hneg] with t ht
      exact abs_of_neg ht
    refine (hd.neg.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [abs_of_neg hneg, neg_mul]
  · have hev : (fun t => |(A t).det|) =ᶠ[𝓝 t₀] fun t => (A t).det := by
      filter_upwards [continuousAt_const.eventually_lt hd.continuousAt hpos] with t ht
      exact abs_of_pos ht
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [abs_of_pos hpos]

/-- **Derivative of the volume density.**
`(√|det A|)' = (1/2) * √|det A| * tr (A⁻¹ * A')`. -/
theorem hasDerivAt_sqrt_abs_det (hdet : (A t₀).det ≠ 0) (hA : HasDerivAt A B t₀) :
    HasDerivAt (fun t => Real.sqrt |(A t).det|)
      ((1 / 2 : ℝ) * Real.sqrt |(A t₀).det| * ((A t₀)⁻¹ * B).trace) t₀ := by
  have hpos : 0 < Real.sqrt |(A t₀).det| := Real.sqrt_pos.mpr (abs_pos.mpr hdet)
  have hsq : Real.sqrt |(A t₀).det| * Real.sqrt |(A t₀).det| = |(A t₀).det| :=
    Real.mul_self_sqrt (abs_nonneg _)
  refine ((hasDerivAt_abs_det hdet hA).sqrt (abs_ne_zero.mpr hdet)).congr_deriv ?_
  rw [div_eq_iff (mul_pos two_pos hpos).ne']
  linear_combination (-((A t₀)⁻¹ * B).trace) * hsq

/-- **Derivative of the volume density of the inverse.**
`(√|det A⁻¹|)' = -(1/2) * √|det A⁻¹| * tr (A⁻¹ * A')`. -/
theorem hasDerivAt_sqrt_abs_inv_det (hdet : (A t₀).det ≠ 0) (hA : HasDerivAt A B t₀) :
    HasDerivAt (fun t => Real.sqrt |(A t)⁻¹.det|)
      (-(1 / 2 : ℝ) * Real.sqrt |(A t₀)⁻¹.det| * ((A t₀)⁻¹ * B).trace) t₀ := by
  have hu : IsUnit (A t₀).det := isUnit_iff_ne_zero.mpr hdet
  have hdet' : (A t₀)⁻¹.det ≠ 0 := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
    exact inv_ne_zero hdet
  have htr : ((A t₀)⁻¹⁻¹ * (-(A t₀)⁻¹ * B * (A t₀)⁻¹)).trace = -((A t₀)⁻¹ * B).trace := by
    rw [Matrix.nonsing_inv_nonsing_inv _ hu, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_neg,
      Matrix.trace_neg, Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ hu,
      Matrix.trace_mul_comm]
  refine (hasDerivAt_sqrt_abs_det hdet' (hasDerivAt_matrix_inv hdet hA)).congr_deriv ?_
  rw [htr]
  ring

end Volume

/-! ## Smoothness -/

section Smoothness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {n : WithTop ℕ∞} {M : E → Mat4} {x₀ : E}

/-- The determinant of a `C^n` matrix field is `C^n`: it is a polynomial in the entries. -/
theorem contDiffAt_det (hM : ContDiffAt ℝ n M x₀) :
    ContDiffAt ℝ n (fun x => (M x).det) x₀ := by
  simp only [Matrix.det_apply']
  exact ContDiffAt.sum fun σ _ =>
    contDiffAt_const.mul (contDiffAt_prod fun i _ => contDiffAt_matrix_apply hM (σ i) i)

/-- The determinant of a `C^n` matrix field is `C^n`. -/
theorem contDiff_det (hM : ContDiff ℝ n M) : ContDiff ℝ n (fun x => (M x).det) :=
  contDiff_iff_contDiffAt.2 fun _ => contDiffAt_det hM.contDiffAt

/-- Replacing one row of a `C^n` matrix field by a constant row gives a `C^n` field. -/
theorem contDiffAt_updateRow (hM : ContDiffAt ℝ n M x₀) (j : Fin 4) (v : Fin 4 → ℝ) :
    ContDiffAt ℝ n (fun x => (M x).updateRow j v) x₀ := by
  refine contDiffAt_of_matrix_apply fun i k => ?_
  simp only [Matrix.updateRow_apply]
  by_cases h : i = j
  · simpa only [if_pos h] using contDiffAt_const
  · simpa only [if_neg h] using contDiffAt_matrix_apply hM i k

/-- The adjugate of a `C^n` matrix field is `C^n`: each entry is a cofactor. -/
theorem contDiffAt_adjugate (hM : ContDiffAt ℝ n M x₀) :
    ContDiffAt ℝ n (fun x => (M x).adjugate) x₀ := by
  refine contDiffAt_of_matrix_apply fun i j => ?_
  simp only [Matrix.adjugate_apply]
  exact contDiffAt_det (contDiffAt_updateRow hM j (Pi.single i 1))

/-- The adjugate of a `C^n` matrix field is `C^n`. -/
theorem contDiff_adjugate (hM : ContDiff ℝ n M) : ContDiff ℝ n (fun x => (M x).adjugate) :=
  contDiff_iff_contDiffAt.2 fun _ => contDiffAt_adjugate hM.contDiffAt

/-- The inverse of a `C^n` matrix field is `C^n` wherever the determinant is nonzero.
This is Cramer's rule `M⁻¹ = (det M)⁻¹ • adj M`. -/
theorem contDiffAt_matrix_inv (hM : ContDiffAt ℝ n M x₀) (hdet : (M x₀).det ≠ 0) :
    ContDiffAt ℝ n (fun x => (M x)⁻¹) x₀ := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv]
  exact ((contDiffAt_det hM).inv hdet).smul (contDiffAt_adjugate hM)

/-- The inverse of an everywhere invertible `C^n` matrix field is `C^n`. -/
theorem contDiff_matrix_inv (hM : ContDiff ℝ n M) (hdet : ∀ x, (M x).det ≠ 0) :
    ContDiff ℝ n (fun x => (M x)⁻¹) :=
  contDiff_iff_contDiffAt.2 fun x => contDiffAt_matrix_inv hM.contDiffAt (hdet x)

/-- The absolute value of a `C^n` real function is `C^n` away from its zeros, at every
order including the analytic one: the sign is constant near the point. -/
theorem contDiffAt_abs_of_ne_zero {f : E → ℝ} (hf : ContDiffAt ℝ n f x₀) (h0 : f x₀ ≠ 0) :
    ContDiffAt ℝ n (fun x => |f x|) x₀ := by
  rcases lt_or_gt_of_ne h0 with hneg | hpos
  · exact hf.neg.congr_of_eventuallyEq
      ((hf.continuousAt.eventually_lt continuousAt_const hneg).mono fun x hx => abs_of_neg hx)
  · exact hf.congr_of_eventuallyEq
      ((continuousAt_const.eventually_lt hf.continuousAt hpos).mono fun x hx => abs_of_pos hx)

/-- The volume density `√|det M|` of a `C^n` matrix field is `C^n` wherever the
determinant is nonzero. -/
theorem contDiffAt_sqrt_abs_det (hM : ContDiffAt ℝ n M x₀) (hdet : (M x₀).det ≠ 0) :
    ContDiffAt ℝ n (fun x => Real.sqrt |(M x).det|) x₀ :=
  (contDiffAt_abs_of_ne_zero (contDiffAt_det hM) hdet).sqrt (abs_ne_zero.mpr hdet)

/-- The volume density of an everywhere invertible `C^n` matrix field is `C^n`. -/
theorem contDiff_sqrt_abs_det (hM : ContDiff ℝ n M) (hdet : ∀ x, (M x).det ≠ 0) :
    ContDiff ℝ n (fun x => Real.sqrt |(M x).det|) :=
  contDiff_iff_contDiffAt.2 fun x => contDiffAt_sqrt_abs_det hM.contDiffAt (hdet x)

end Smoothness

end RecognitionPhysics.Physics.Gravity
