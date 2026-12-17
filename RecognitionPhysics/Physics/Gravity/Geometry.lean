import RecognitionPhysics.Physics.Gravity.Calculus4D
import RecognitionPhysics.Physics.Gravity.MatrixCalculus

/-!
# Smooth metrics and Levi-Civita curvature in four coordinates

Total formulas on matrix fields allow parameter differentiation. The geometric
identities use symmetry, nondegeneracy and smoothness, with no signature choice.
-/

open scoped ContDiff Topology Matrix.Norms.Elementwise

namespace RecognitionPhysics.Physics.Gravity

noncomputable section

structure SmoothMetric where
  val : Coord → Mat4
  symm : ∀ x, (val x).transpose = val x
  nondeg : ∀ x, (val x).det ≠ 0
  smooth : ContDiff ℝ ∞ val

namespace SmoothMetric

variable (g : SmoothMetric)

def inv (x : Coord) : Mat4 := (g.val x)⁻¹
def vol (x : Coord) : ℝ := Real.sqrt |(g.val x).det|

theorem symm_apply (x : Coord) (i j : Fin 4) : g.val x i j = g.val x j i :=
  congrArg (fun A : Mat4 => A j i) (g.symm x)

theorem inv_symm (x : Coord) : (g.inv x).transpose = g.inv x := by
  rw [inv, Matrix.transpose_nonsing_inv, g.symm]

theorem inv_symm_apply (x : Coord) (i j : Fin 4) : g.inv x i j = g.inv x j i :=
  congrArg (fun A : Mat4 => A j i) (g.inv_symm x)

theorem inv_smooth : ContDiff ℝ ∞ g.inv := contDiff_matrix_inv g.smooth g.nondeg

theorem mul_inv (x : Coord) : g.val x * g.inv x = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (g.nondeg x))

theorem inv_mul (x : Coord) : g.inv x * g.val x = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (g.nondeg x))

theorem inv_inv (x : Coord) : (g.inv x)⁻¹ = g.val x :=
  Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr (g.nondeg x))

theorem inv_det_ne_zero (x : Coord) : (g.inv x).det ≠ 0 := by
  rw [inv, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
  exact inv_ne_zero (g.nondeg x)

theorem vol_pos (x : Coord) : 0 < g.vol x := Real.sqrt_pos.mpr (abs_pos.mpr (g.nondeg x))

theorem vol_ne_zero (x : Coord) : g.vol x ≠ 0 := (g.vol_pos x).ne'

theorem vol_smooth : ContDiff ℝ ∞ g.vol := contDiff_sqrt_abs_det g.smooth g.nondeg

end SmoothMetric

section Fields

variable (M : Coord → Mat4) (x : Coord)

def christoffelOf (ρ μ ν : Fin 4) : ℝ :=
  (1 / 2 : ℝ) * ∑ l, (M x)⁻¹ ρ l *
    (partialDeriv ν (fun y => M y μ l) x + partialDeriv μ (fun y => M y ν l) x -
      partialDeriv l (fun y => M y μ ν) x)

def riemannOf (ρ σ μ ν : Fin 4) : ℝ :=
  partialDeriv μ (fun y => christoffelOf M y ρ ν σ) x -
  partialDeriv ν (fun y => christoffelOf M y ρ μ σ) x +
  ∑ l, (christoffelOf M x ρ μ l * christoffelOf M x l ν σ -
    christoffelOf M x ρ ν l * christoffelOf M x l μ σ)

def ricciOf (μ ν : Fin 4) : ℝ := ∑ ρ, riemannOf M x ρ μ ρ ν
def ricciScalarOf : ℝ := ∑ μ, ∑ ν, (M x)⁻¹ μ ν * ricciOf M x μ ν
def einsteinOf (μ ν : Fin 4) : ℝ := ricciOf M x μ ν - 1 / 2 * ricciScalarOf M x * M x μ ν
def ehDensityOf : ℝ := ricciScalarOf M x * Real.sqrt |(M x).det|

end Fields

variable (g : SmoothMetric)

def christoffel := christoffelOf g.val
def riemann := riemannOf g.val
def ricci := ricciOf g.val
def ricciScalar := ricciScalarOf g.val
def einstein := einsteinOf g.val
def ehDensity := ehDensityOf g.val

theorem christoffel_smooth (ρ μ ν : Fin 4) :
    ContDiff ℝ ∞ (fun x => christoffel g x ρ μ ν) := by
  have d (i j k) := partialDeriv_contDiff_infty i (contDiff_matrix_apply g.smooth j k)
  unfold christoffel christoffelOf
  refine contDiff_const.mul (ContDiff.sum fun l _ => ?_)
  exact (contDiff_matrix_apply g.inv_smooth ρ l).mul
    (((d ν μ l).add (d μ ν l)).sub (d l μ ν))

theorem riemann_smooth (ρ σ μ ν : Fin 4) :
    ContDiff ℝ ∞ (fun x => riemann g x ρ σ μ ν) := by
  have c := christoffel_smooth g
  unfold riemann riemannOf
  refine ((partialDeriv_contDiff_infty μ (c ρ ν σ)).sub
    (partialDeriv_contDiff_infty ν (c ρ μ σ))).add (ContDiff.sum fun l _ => ?_)
  exact ((c ρ μ l).mul (c l ν σ)).sub ((c ρ ν l).mul (c l μ σ))

theorem ricci_smooth (μ ν : Fin 4) : ContDiff ℝ ∞ (fun x => ricci g x μ ν) := by
  unfold ricci ricciOf
  exact ContDiff.sum fun ρ _ => riemann_smooth g ρ μ ρ ν

theorem ricciScalar_smooth : ContDiff ℝ ∞ (ricciScalar g) := by
  unfold ricciScalar ricciScalarOf
  exact ContDiff.sum fun μ _ => ContDiff.sum fun ν _ =>
    (contDiff_matrix_apply g.inv_smooth μ ν).mul (ricci_smooth g μ ν)

theorem einstein_smooth (μ ν : Fin 4) : ContDiff ℝ ∞ (fun x => einstein g x μ ν) :=
  (ricci_smooth g μ ν).sub ((contDiff_const.mul (ricciScalar_smooth g)).mul
    (contDiff_matrix_apply g.smooth μ ν))

theorem ehDensity_smooth : ContDiff ℝ ∞ (ehDensity g) :=
  (ricciScalar_smooth g).mul g.vol_smooth

variable (x : Coord)

theorem christoffel_symm (ρ μ ν : Fin 4) :
    christoffel g x ρ μ ν = christoffel g x ρ ν μ := by
  unfold christoffel christoffelOf
  rw [show (fun y => g.val y μ ν) = (fun y => g.val y ν μ) from funext (fun y => g.symm_apply y μ ν)]
  simp only [add_comm]

/-- Lowering the first index eliminates the inverse matrix. -/
theorem christoffel_lower (i j k : Fin 4) :
    ∑ l, g.val x i l * christoffel g x l j k =
      1 / 2 * (partialDeriv k (fun y => g.val y j i) x +
        partialDeriv j (fun y => g.val y k i) x - partialDeriv i (fun y => g.val y j k) x) := by
  let b : Fin 4 → ℝ := fun m => partialDeriv k (fun y => g.val y j m) x +
    partialDeriv j (fun y => g.val y k m) x - partialDeriv m (fun y => g.val y j k) x
  change ∑ l, g.val x i l * (1 / 2 * ∑ m, g.inv x l m * b m) = 1 / 2 * b i
  simp only [mul_left_comm (g.val x i _) (1 / 2), ← Finset.mul_sum]
  congr 1
  simp only [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, ← Matrix.mul_apply, g.mul_inv, Matrix.one_apply]
  simp

theorem metric_compat_cov (ρ μ ν : Fin 4) :
    partialDeriv ρ (fun y => g.val y μ ν) x =
      ∑ l, (christoffel g x l ρ μ * g.val x l ν + christoffel g x l ρ ν * g.val x μ l) := by
  rw [Finset.sum_add_distrib]
  simp only [g.symm_apply x _ ν, mul_comm (christoffel g x _ _ _), christoffel_lower]
  rw [show (fun y => g.val y ν μ) = (fun y => g.val y μ ν) from funext (fun y => g.symm_apply y ν μ)]
  ring

private def connection (ρ : Fin 4) : Mat4 := Matrix.of fun i j => christoffel g x i ρ j

private theorem metric_ray (ρ : Fin 4) :
    HasDerivAt (fun t : ℝ => g.val (x + t • (Pi.single ρ 1 : Coord)))
      ((connection g x ρ).transpose * g.val x + g.val x * connection g x ρ) 0 := by
  apply hasDerivAt_of_matrix_apply
  intro i j
  refine (hasDerivAt_coordRay ρ
    ((contDiff_matrix_apply g.smooth i j).differentiable (by simp) x)).congr_deriv ?_
  simp only [metric_compat_cov, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
    connection, Matrix.of_apply, Finset.sum_add_distrib, mul_comm (g.val x i _)]

theorem metric_compat_contra (ρ μ ν : Fin 4) :
    partialDeriv ρ (fun y => g.inv y μ ν) x =
      -∑ l, (christoffel g x μ ρ l * g.inv x l ν + christoffel g x ν ρ l * g.inv x μ l) := by
  have hd := hasDerivAt_matrix_inv (by simpa using g.nondeg x) (metric_ray g x ρ)
  have hi := hasDerivAt_coordRay ρ
    ((contDiff_matrix_apply g.inv_smooth μ ν).differentiable (by simp) x)
  simp only [zero_smul, add_zero] at hd
  rw [hi.unique (hasDerivAt_matrix_apply hd μ ν)]
  let A := connection g x ρ
  change (-g.inv x * (A.transpose * g.val x + g.val x * A) * g.inv x) μ ν = _
  rw [Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_add, Matrix.add_mul,
    ← Matrix.mul_assoc (g.inv x) (g.val x), g.inv_mul, Matrix.one_mul,
    Matrix.mul_assoc (g.inv x) _ (g.inv x), Matrix.mul_assoc A.transpose,
    g.mul_inv, Matrix.mul_one, add_comm]
  simp only [Matrix.neg_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
    A, connection, Matrix.of_apply, Finset.sum_add_distrib, mul_comm (g.inv x μ _)]

theorem christoffel_contract_eq_deriv_vol (μ : Fin 4) :
    g.vol x * (∑ ρ, christoffel g x ρ ρ μ) = partialDeriv μ g.vol x := by
  have hd := hasDerivAt_sqrt_abs_det (by simpa using g.nondeg x) (metric_ray g x μ)
  simp only [zero_smul, add_zero] at hd
  rw [(hasDerivAt_coordRay μ (g.vol_smooth.differentiable (by simp) x)).unique hd]
  let A := connection g x μ
  have tr : (g.inv x * (A.transpose * g.val x + g.val x * A)).trace = A.trace + A.trace := by
    rw [Matrix.mul_add, Matrix.trace_add, ← Matrix.mul_assoc (g.inv x) (g.val x),
      g.inv_mul, Matrix.one_mul, Matrix.trace_mul_comm, Matrix.mul_assoc, g.mul_inv,
      Matrix.mul_one, Matrix.trace_transpose]
  have ht : (∑ ρ, christoffel g x ρ ρ μ) = A.trace :=
    Finset.sum_congr rfl fun ρ _ => christoffel_symm g x ρ ρ μ
  change _ = 1 / 2 * g.vol x * (g.inv x * (A.transpose * g.val x + g.val x * A)).trace
  rw [ht, tr]
  ring

private def connectionTrace (μ : Fin 4) : ℝ := ∑ i, christoffel g x i i μ

private theorem trace_smooth (μ : Fin 4) :
    ContDiff ℝ ∞ (fun y => connectionTrace g y μ) := by
  unfold connectionTrace
  exact ContDiff.sum fun i _ => christoffel_smooth g i i μ

/-- The curl of the connection trace vanishes by equality of the mixed
partials of the volume. Multiplication by the volume avoids a quotient. -/
private theorem trace_curl (μ ν : Fin 4) :
    ∑ i, partialDeriv ν (fun y => christoffel g y i i μ) x =
    ∑ i, partialDeriv μ (fun y => christoffel g y i i ν) x := by
  have h (a b : Fin 4) :
      partialDeriv a (partialDeriv b g.vol) x =
      g.vol x * connectionTrace g x a * connectionTrace g x b +
        g.vol x * ∑ i, partialDeriv a (fun y => christoffel g y i i b) x := by
    rw [show partialDeriv b g.vol = (fun y => g.vol y * connectionTrace g y b)
          from funext (fun y => (christoffel_contract_eq_deriv_vol g y b).symm),
        partialDeriv_mul a (g.vol_smooth.differentiable (by simp) x)
          ((trace_smooth g b).differentiable (by simp) x),
        ← christoffel_contract_eq_deriv_vol]
    unfold connectionTrace
    rw [partialDeriv_sum a (u := fun i y => christoffel g y i i b)
      (fun i _ => (christoffel_smooth g i i b).differentiable (by simp) x)]
  have he := partialDeriv_comm_infty ν μ g.vol_smooth x
  rw [h, h, mul_right_comm (g.vol x) (connectionTrace g x ν)] at he
  exact mul_left_cancel₀ (g.vol_ne_zero x) (add_left_cancel he)

theorem ricci_symm (μ ν : Fin 4) : ricci g x μ ν = ricci g x ν μ := by
  have quad : ∑ i, ∑ j, christoffel g x i ν j * christoffel g x j i μ =
      ∑ i, ∑ j, christoffel g x i μ j * christoffel g x j i ν := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [christoffel_symm g x j ν i, christoffel_symm g x i j μ, mul_comm]
  change (∑ i, (partialDeriv i (fun y => christoffel g y i ν μ) x -
    partialDeriv ν (fun y => christoffel g y i i μ) x + ∑ j,
    (christoffel g x i i j * christoffel g x j ν μ - christoffel g x i ν j * christoffel g x j i μ))) =
    ∑ i, (partialDeriv i (fun y => christoffel g y i μ ν) x -
    partialDeriv μ (fun y => christoffel g y i i ν) x + ∑ j,
    (christoffel g x i i j * christoffel g x j μ ν - christoffel g x i μ j * christoffel g x j i ν))
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, trace_curl g x μ ν, quad,
    christoffel_symm g _ _ ν μ]

theorem einstein_symm (μ ν : Fin 4) : einstein g x μ ν = einstein g x ν μ := by
  change ricci g x μ ν - _ = ricci g x ν μ - _
  rw [ricci_symm, g.symm_apply x μ ν]

theorem einstein_trace :
    ∑ μ, ∑ ν, g.inv x μ ν * einstein g x μ ν = -ricciScalar g x := by
  have h (i : Fin 4) : ∑ j, g.inv x i j * g.val x i j = 1 := by
    simp only [g.symm_apply x i _, ← Matrix.mul_apply, g.inv_mul, Matrix.one_apply_eq]
  change (∑ i, ∑ j, g.inv x i j * (ricci g x i j - 1 / 2 * ricciScalar g x * g.val x i j)) = _
  simp only [mul_sub, Finset.sum_sub_distrib, mul_left_comm (g.inv x _ _) (1 / 2 * ricciScalar g x),
    ← Finset.mul_sum, h]
  change ricciScalar g x - _ = _
  simp
  ring

theorem einstein_zero_iff_ricci_zero :
    (∀ μ ν, einstein g x μ ν = 0) ↔ (∀ μ ν, ricci g x μ ν = 0) := by
  constructor
  · intro he μ ν
    have t := einstein_trace g x
    simp [he] at t
    have h := he μ ν
    change ricci g x μ ν - 1 / 2 * ricciScalar g x * g.val x μ ν = 0 at h
    simpa [t] using h
  · intro hr μ ν
    have hs : ricciScalar g x = 0 := by
      change (∑ i, ∑ j, g.inv x i j * ricci g x i j) = 0
      simp [hr]
    change ricci g x μ ν - 1 / 2 * ricciScalar g x * g.val x μ ν = 0
    simp [hr, hs]

theorem voss_weyl_divergence (V : Coord → Fin 4 → ℝ)
    (hV : ∀ ρ, DifferentiableAt ℝ (fun y => V y ρ) x) :
    ∑ ρ, partialDeriv ρ (fun y => g.vol y * V y ρ) x =
      g.vol x * ∑ ρ, (partialDeriv ρ (fun y => V y ρ) x +
        ∑ l, christoffel g x ρ ρ l * V x l) := by
  simp only [partialDeriv_mul _ (g.vol_smooth.differentiable (by simp) x) (hV _),
    ← christoffel_contract_eq_deriv_vol, Finset.sum_add_distrib, mul_add]
  rw [add_comm, ← Finset.mul_sum]
  congr 1
  simp only [mul_assoc, Finset.sum_mul, ← Finset.mul_sum]
  rw [Finset.sum_comm]

/-! ## Two diagonal metrics -/

def minkowskiMetric : SmoothMetric where
  val _ := Matrix.diagonal ![-1, 1, 1, 1]
  symm _ := Matrix.diagonal_transpose _
  nondeg _ := by norm_num [Matrix.det_diagonal, Fin.prod_univ_succ]
  smooth := contDiff_const

theorem minkowski_christoffel_zero (ρ μ ν : Fin 4) :
    christoffel minkowskiMetric x ρ μ ν = 0 := by
  simp [christoffel, christoffelOf, minkowskiMetric]

theorem minkowski_ricci_zero (μ ν : Fin 4) : ricci minkowskiMetric x μ ν = 0 := by
  have h : ∀ y i j k, christoffelOf minkowskiMetric.val y i j k = 0 :=
    minkowski_christoffel_zero
  simp [ricci, ricciOf, riemannOf, h]

theorem minkowski_einstein_zero (μ ν : Fin 4) : einstein minkowskiMetric x μ ν = 0 :=
  (einstein_zero_iff_ricci_zero minkowskiMetric x).mpr (minkowski_ricci_zero x) μ ν

def curvedLorentzianMetric : SmoothMetric where
  val y := Matrix.diagonal ![-1, 1, 1, 1 + (y 0)^2]
  symm _ := Matrix.diagonal_transpose _
  nondeg y := by
    simp [Matrix.det_diagonal, Fin.prod_univ_succ]
    nlinarith [sq_nonneg (y 0)]
  smooth := by
    apply contDiff_of_matrix_apply
    intro i j
    simp only [Matrix.diagonal_apply]
    by_cases h : i = j
    · subst j
      simp only [if_true]
      fin_cases i <;> simp <;> fun_prop
    · simp [h, contDiff_const]

private theorem coord_zero_partial (i : Fin 4) :
    partialDeriv i (fun y => y 0) x = if i = 0 then 1 else 0 := by
  rw [partialDeriv, (hasFDerivAt_apply (𝕜 := ℝ) 0 x).fderiv]
  simp [Pi.single_apply, eq_comm]

private theorem curved_partial (i j k : Fin 4) :
    partialDeriv i (fun y => curvedLorentzianMetric.val y j k) x =
      if j = 3 ∧ k = 3 ∧ i = 0 then 2 * x 0 else 0 := by
  have hd : DifferentiableAt ℝ (fun y : Coord => y 0) x := by fun_prop
  by_cases h : j = k
  · subst k
    simp only [curvedLorentzianMetric, Matrix.diagonal_apply_eq]
    by_cases hj : j = 3
    · subst j
      simp [pow_two]
      rw [partialDeriv_add i (differentiableAt_const _) (hd.fun_mul hd),
        partialDeriv_mul i hd hd, coord_zero_partial]
      split <;> simp
      ring
    simp only [hj, false_and, if_false]
    fin_cases j <;> simp_all
  · have hn : ¬(j = 3 ∧ k = 3 ∧ i = 0) := fun h' => h (h'.1.trans h'.2.1.symm)
    simp [curvedLorentzianMetric, h, hn]

private theorem curved_time_connection (i j : Fin 4) :
    christoffel curvedLorentzianMetric x i j 0 =
      if j = 3 then curvedLorentzianMetric.inv x i 3 * x 0 else 0 := by
  unfold christoffel christoffelOf
  by_cases h : j = 3
  · simp [curved_partial, h, SmoothMetric.inv, mul_ite]
    ring
  · simp [curved_partial, h]

/-- At the origin all connection coefficients vanish, but the derivative
of the time component of the connection trace is one. -/
theorem curvedLorentzian_ricci_time : ricci curvedLorentzianMetric 0 0 0 = -1 := by
  let m := curvedLorentzianMetric
  have c (y : Coord) (i j : Fin 4) : christoffelOf m.val y i j 0 =
      if j = 3 then m.inv y i 3 * y 0 else 0 := curved_time_connection y i j
  have z (i j k) : christoffelOf m.val 0 i j k = 0 := by
    simp [christoffelOf, m, curved_partial]
  have hi : m.inv 0 3 3 = 1 := by
    have h := congrArg (fun A : Mat4 => A 3 3) (m.inv_mul 0)
    simpa [Matrix.mul_apply, curvedLorentzianMetric, Matrix.diagonal_apply, m] using h
  change ricci m 0 0 0 = _
  simp only [ricci, ricciOf, riemannOf, z, zero_mul, sub_zero, Finset.sum_const_zero, add_zero]
  simp [c, Fin.sum_univ_succ]
  rw [partialDeriv_mul 0 ((contDiff_matrix_apply m.inv_smooth 3 3).differentiable
    (by simp) 0) (by fun_prop), coord_zero_partial, hi]
  simp

theorem curvedLorentzian_einstein_ne_zero :
    ∃ y μ ν, einstein curvedLorentzianMetric y μ ν ≠ 0 := by
  by_contra! h
  have hz := (einstein_zero_iff_ricci_zero _ 0).mp (h 0) 0 0
  rw [curvedLorentzian_ricci_time] at hz
  norm_num at hz

end

end RecognitionPhysics.Physics.Gravity
