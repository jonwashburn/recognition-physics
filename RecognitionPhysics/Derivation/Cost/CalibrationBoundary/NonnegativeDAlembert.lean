import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import RecognitionPhysics.Derivation.Cost.CalibrationBoundary.Basic

namespace RecognitionPhysics.Derivation
namespace Cost
namespace CalibrationBoundary

variable {G : Type*} [CommGroup G]

abbrev AdditiveCoordinate (G : Type*) [CommGroup G] := Additive G →+ ℝ

noncomputable def coshOfAdditive (a : AdditiveCoordinate G) : G → ℝ :=
  fun x => Real.cosh (a (Additive.ofMul x))

@[simp] theorem coshOfAdditive_apply (a : AdditiveCoordinate G) (x : G) :
    coshOfAdditive a x = Real.cosh (a (Additive.ofMul x)) := rfl

@[simp] theorem additiveCoordinate_one (a : AdditiveCoordinate G) :
    a (Additive.ofMul (1 : G)) = 0 := by
  change a 0 = 0
  exact map_zero a

@[simp] theorem additiveCoordinate_mul (a : AdditiveCoordinate G) (x y : G) :
    a (Additive.ofMul (x * y)) = a (Additive.ofMul x) + a (Additive.ofMul y) := by
  change a (Additive.ofMul x + Additive.ofMul y) = _
  exact map_add a _ _

@[simp] theorem additiveCoordinate_inv (a : AdditiveCoordinate G) (x : G) :
    a (Additive.ofMul x⁻¹) = -a (Additive.ofMul x) := by
  change a (-Additive.ofMul x) = -a (Additive.ofMul x)
  exact map_neg a _

theorem additiveCoordinate_div (a : AdditiveCoordinate G) (x y : G) :
    a (Additive.ofMul (x / y)) = a (Additive.ofMul x) - a (Additive.ofMul y) := by
  simp [div_eq_mul_inv, sub_eq_add_neg]

@[simp] theorem coshOfAdditive_one (a : AdditiveCoordinate G) :
    coshOfAdditive a 1 = 1 := by
  simp [coshOfAdditive]

theorem one_le_coshOfAdditive (a : AdditiveCoordinate G) (x : G) :
    1 ≤ coshOfAdditive a x := by
  exact Real.one_le_cosh _

theorem cosh_add_add_cosh_sub (u v : ℝ) :
    Real.cosh (u + v) + Real.cosh (u - v) = 2 * Real.cosh u * Real.cosh v := by
  rw [Real.cosh_add, Real.cosh_sub]
  ring

theorem dAlembert_coshOfAdditive (a : AdditiveCoordinate G) :
    DAlembert (coshOfAdditive a) := by
  intro x y
  rw [coshOfAdditive_apply, coshOfAdditive_apply, coshOfAdditive_apply,
    coshOfAdditive_apply, additiveCoordinate_mul, additiveCoordinate_div]
  exact cosh_add_add_cosh_sub (a (Additive.ofMul x)) (a (Additive.ofMul y))

theorem coshOfAdditive_nonnegativeHypotheses (a : AdditiveCoordinate G) :
    (∀ x : G, 1 ≤ coshOfAdditive a x) ∧
      coshOfAdditive a 1 = 1 ∧
      DAlembert (coshOfAdditive a) :=
  ⟨one_le_coshOfAdditive a, coshOfAdditive_one a, dAlembert_coshOfAdditive a⟩

noncomputable def arcoshCoordinate (H : G → ℝ) (_hLower : ∀ x : G, 1 ≤ H x) : G → ℝ :=
  fun x => Real.arcosh (H x)

omit [CommGroup G] in
theorem arcoshCoordinate_nonneg (H : G → ℝ) (hLower : ∀ x : G, 1 ≤ H x) (x : G) :
    0 ≤ arcoshCoordinate H hLower x := by
  exact Real.arcosh_nonneg (hLower x)

omit [CommGroup G] in
theorem cosh_arcoshCoordinate (H : G → ℝ) (hLower : ∀ x : G, 1 ≤ H x) (x : G) :
    Real.cosh (arcoshCoordinate H hLower x) = H x := by
  exact Real.cosh_arcosh (hLower x)

def NonnegativeDAlembertClassifierTarget : Prop :=
  ∀ {G : Type*} [CommGroup G] (H : G → ℝ),
    (∀ x : G, 1 ≤ H x) →
    H 1 = 1 →
    DAlembert H →
    ∃ a : AdditiveCoordinate G, ∀ x : G, H x = coshOfAdditive a x

set_option maxHeartbeats 800000 in
theorem nonnegativeDAlembertClassifierTarget :
    NonnegativeDAlembertClassifierTarget := by
  intro G _ H hLower hOne hDA
  by_cases hconst : ∀ x : G, H x = 1
  · refine ⟨0, ?_⟩
    intro x
    simp [coshOfAdditive, hconst x]
  · push_neg at hconst
    rcases hconst with ⟨g, hg_ne⟩
    have hg_gt : 1 < H g := lt_of_le_of_ne (hLower g) (Ne.symm hg_ne)
    have hRecip : ∀ x : G, H x⁻¹ = H x :=
      DAlembert.reciprocal_of_identity hDA hOne
    let A : ℝ := H g
    let s : ℝ := Real.sqrt (A ^ 2 - 1)
    let S : G → ℝ := fun x => (H (x * g) - H (x / g)) / 2
    have hA_gt : 1 < A := hg_gt
    have hA_pos : 0 < A := by linarith
    have hs_arg_pos : 0 < A ^ 2 - 1 := by nlinarith
    have hs_pos : 0 < s := Real.sqrt_pos_of_pos hs_arg_pos
    have hs_ne : s ≠ 0 := ne_of_gt hs_pos
    have hs_sq : s ^ 2 = A ^ 2 - 1 := by
      exact Real.sq_sqrt (le_of_lt hs_arg_pos)
    have hS_def : ∀ x : G, S x = (H (x * g) - H (x / g)) / 2 := by
      intro x
      rfl
    have hsum_g : ∀ x : G, H (x * g) + H (x / g) = 2 * H x * A := by
      intro x
      simpa [A] using hDA x g
    have hHg_plus : ∀ x : G, H (x * g) = A * H x + S x := by
      intro x
      have hsum := hsum_g x
      have hS := hS_def x
      nlinarith
    have hHg_minus : ∀ x : G, H (x / g) = A * H x - S x := by
      intro x
      have hsum := hsum_g x
      have hS := hS_def x
      nlinarith
    have hS_one : S 1 = 0 := by
      have hginv : H g⁻¹ = H g := hRecip g
      simp [S, div_eq_mul_inv, hginv]
    have hS_g : S g = s ^ 2 := by
      have hgg := hDA g g
      have hSg := hS_def g
      have hsq := hs_sq
      simp [hOne] at hgg hSg
      nlinarith
    have hS_inv : ∀ x : G, S x⁻¹ = -S x := by
      intro x
      have h1 : H (x⁻¹ * g) = H (x / g) := by
        have := hRecip (x / g)
        rw [← this]
        congr 1
        simp [div_eq_mul_inv, mul_comm]
      have h2 : H (x⁻¹ / g) = H (x * g) := by
        have := hRecip (x * g)
        rw [← this]
        congr 1
        simp [div_eq_mul_inv, mul_comm]
      simp [S, h1, h2]
      ring
    have hH_inv : ∀ x : G, H x⁻¹ = H x := hRecip
    have hS_add : ∀ x y : G, S (x * y) = S x * H y + H x * S y := by
      intro x y
      have h1 := hDA (x * g) y
      have h2 := hDA (x / g) y
      have h3 := hDA x (y * g)
      have h4 := hDA x (y / g)
      have h1' :
          H (x * y * g) + H (x * g / y) = 2 * H (x * g) * H y := by
        simpa [mul_assoc, mul_left_comm, mul_comm, div_eq_mul_inv] using h1
      have h2' :
          H (x * y / g) + H (x / (y * g)) = 2 * H (x / g) * H y := by
        simpa [mul_assoc, mul_left_comm, mul_comm, div_eq_mul_inv] using h2
      have h3' :
          H (x * y * g) + H (x / (y * g)) = 2 * H x * H (y * g) := by
        simpa [mul_assoc, mul_left_comm, mul_comm, div_eq_mul_inv] using h3
      have h4' :
          H (x * y / g) + H (x * g / y) = 2 * H x * H (y / g) := by
        simpa [mul_assoc, mul_left_comm, mul_comm, div_eq_mul_inv] using h4
      have h1r :
          H (x * y * g) + H (x * g / y) =
            2 * (A * H x + S x) * H y := by
        simpa [hHg_plus x] using h1'
      have h2r :
          H (x * y / g) + H (x / (y * g)) =
            2 * (A * H x - S x) * H y := by
        simpa [hHg_minus x] using h2'
      have h3r :
          H (x * y * g) + H (x / (y * g)) =
            2 * H x * (A * H y + S y) := by
        simpa [hHg_plus y] using h3'
      have h4r :
          H (x * y / g) + H (x * g / y) =
            2 * H x * (A * H y - S y) := by
        simpa [hHg_minus y] using h4'
      have hdiff :
          H (x * y * g) - H (x * y / g) =
            2 * (S x * H y + H x * S y) := by
        nlinarith
      have hSxy := hS_def (x * y)
      rw [hSxy, hdiff]
      ring
    have hS_div : ∀ x y : G, S (x / y) = S x * H y - H x * S y := by
      intro x y
      have h := hS_add x y⁻¹
      have hHy : H y⁻¹ = H y := hH_inv y
      have hSy : S y⁻¹ = -S y := hS_inv y
      simpa [div_eq_mul_inv, hHy, hSy] using h
    have hprod : ∀ x : G, H (x * g) * H (x / g) = H x ^ 2 + A ^ 2 - 1 := by
      intro x
      have h := hDA (x * g) (x / g)
      have hx := hDA x x
      have hg := hDA g g
      have hleft1 : (x * g) * (x / g) = x * x := by
        simp [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
      have hleft2 : (x * g) / (x / g) = g * g := by
        simp [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
      have hxdiv : x / x = (1 : G) := by
        simp
      have hgdiv : g / g = (1 : G) := by
        simp
      rw [hleft1, hleft2] at h
      rw [hxdiv, hOne] at hx
      rw [hgdiv, hOne] at hg
      nlinarith
    have hS_sq : ∀ x : G, S x ^ 2 = s ^ 2 * (H x ^ 2 - 1) := by
      intro x
      have hsum := hsum_g x
      have hpr := hprod x
      have hSx := hS_def x
      have hsq := hs_sq
      have hdiff :
          (H (x * g) - H (x / g)) ^ 2 =
            (H (x * g) + H (x / g)) ^ 2 -
              4 * (H (x * g) * H (x / g)) := by
        ring
      have hsum_sq :
          (H (x * g) + H (x / g)) ^ 2 = 4 * H x ^ 2 * A ^ 2 := by
        rw [hsum]
        ring
      have hdiff_eval :
          (H (x * g) - H (x / g)) ^ 2 = 4 * s ^ 2 * (H x ^ 2 - 1) := by
        rw [hdiff, hsum_sq, hpr, hsq]
        ring
      have hSx4 : 4 * S x ^ 2 = (H (x * g) - H (x / g)) ^ 2 := by
        rw [hSx]
        ring
      nlinarith
    have hB : ∀ x y : G, s ^ 2 * (H (x * y) - H x * H y) = S x * S y := by
      intro x y
      have hxy := hDA x y
      have hSxy := hS_add x y
      have hSdiv := hS_div x y
      have hsqxy := hS_sq (x * y)
      have hsqdiv := hS_sq (x / y)
      have hHy_pos : 0 < H y := by linarith [hLower y]
      have hHx_pos : 0 < H x := by linarith [hLower x]
      let X : ℝ := H x
      let Y : ℝ := H y
      let Z : ℝ := H (x * y)
      let W : ℝ := H (x / y)
      let U : ℝ := S x
      let V : ℝ := S y
      have hSsqdiff :
          S (x * y) ^ 2 - S (x / y) ^ 2 = 4 * H x * H y * (S x * S y) := by
        rw [hSxy, hSdiv]
        ring
      have hHdiv : W = 2 * X * Y - Z := by
        change H (x / y) = 2 * H x * H y - H (x * y)
        linarith only [hxy]
      have hHsqdiff :
          Z ^ 2 - W ^ 2 = 4 * X * Y * (Z - X * Y) := by
        rw [hHdiv]
        ring
      have hsqdifference :
          S (x * y) ^ 2 - S (x / y) ^ 2 =
            s ^ 2 * (H (x * y) ^ 2 - H (x / y) ^ 2) := by
        rw [hsqxy, hsqdiv]
        ring
      let c : ℝ := 4 * X * Y
      have hX_pos : 0 < X := by
        change 0 < H x
        exact hHx_pos
      have hY_pos : 0 < Y := by
        change 0 < H y
        exact hHy_pos
      have hc : c ≠ 0 := by
        dsimp [c]
        exact mul_ne_zero (mul_ne_zero (by norm_num) (ne_of_gt hX_pos)) (ne_of_gt hY_pos)
      have hmain :
          c * (U * V) = c * (s ^ 2 * (Z - X * Y)) := by
        nlinarith only [hSsqdiff, hHsqdiff, hsqdifference]
      have hcancel := mul_left_cancel₀ hc hmain
      change s ^ 2 * (Z - X * Y) = U * V
      nlinarith only [hcancel]
    let M : G → ℝ := fun x => H x + S x / s
    have hM_mul : ∀ x y : G, M (x * y) = M x * M y := by
      intro x y
      have hSxy := hS_add x y
      have hBxy := hB x y
      have hsne : s ≠ 0 := hs_ne
      simp [M]
      field_simp [hsne]
      nlinarith
    have hM_pos : ∀ x : G, 0 < M x := by
      intro x
      have hsqx := hS_sq x
      have hsne : s ≠ 0 := hs_ne
      have hHx_pos : 0 < H x := by linarith [hLower x]
      have hlt_sq : (S x / s) ^ 2 < (H x) ^ 2 := by
        field_simp [hsne] at hsqx ⊢
        nlinarith [hs_sq, hHx_pos]
      have hlt_abs : |S x / s| < |H x| := sq_lt_sq.mp hlt_sq
      have hlt : -(H x) < S x / s := by
        have hHx_abs : |H x| = H x := abs_of_pos hHx_pos
        simpa [hHx_abs] using (abs_lt.mp hlt_abs).1
      simp [M]
      linarith
    have hM_ne : ∀ x : G, M x ≠ 0 := fun x => ne_of_gt (hM_pos x)
    let a : AdditiveCoordinate G :=
      AddMonoidHom.mk' (fun z : Additive G => Real.log (M (Additive.toMul z))) (by
        intro z w
        change Real.log (M (Additive.toMul z * Additive.toMul w)) =
          Real.log (M (Additive.toMul z)) + Real.log (M (Additive.toMul w))
        rw [hM_mul, Real.log_mul (hM_ne _) (hM_ne _)])
    refine ⟨a, ?_⟩
    intro x
    have hMx_pos : 0 < M x := hM_pos x
    have hMinv : M x⁻¹ = (M x)⁻¹ := by
      have h := hM_mul x x⁻¹
      have hx : x * x⁻¹ = (1 : G) := by
        simp
      have hMone : M 1 = 1 := by
        have h1 : M 1 = M 1 * M 1 := by
          simpa using hM_mul 1 1
        have hpos := hM_pos 1
        nlinarith
      rw [hx, hMone] at h
      exact eq_inv_of_mul_eq_one_right h.symm
    have hSx_inv := hS_inv x
    have hHx_inv := hH_inv x
    have hM_inv_eval : M x⁻¹ = H x - S x / s := by
      simp [M, hHx_inv, hSx_inv]
      ring
    have hH_from_M : H x = (M x + (M x)⁻¹) / 2 := by
      rw [← hMinv, hM_inv_eval]
      simp [M]
    calc
      H x = (M x + (M x)⁻¹) / 2 := hH_from_M
      _ = Real.cosh (Real.log (M x)) := by
        rw [Real.cosh_eq, Real.exp_log hMx_pos]
        rw [Real.exp_neg, Real.exp_log hMx_pos]
      _ = coshOfAdditive a x := by
        rfl

theorem cosh_eq_cosh_iff_abs_eq_abs {u v : ℝ} :
    Real.cosh u = Real.cosh v ↔ |u| = |v| := by
  constructor
  · intro h
    exact le_antisymm
      ((Real.cosh_le_cosh (x := u) (y := v)).mp h.le)
      ((Real.cosh_le_cosh (x := v) (y := u)).mp h.ge)
  · intro h
    exact le_antisymm
      ((Real.cosh_le_cosh (x := u) (y := v)).mpr h.le)
      ((Real.cosh_le_cosh (x := v) (y := u)).mpr h.ge)

theorem eq_or_eq_neg_of_abs_eq_abs {u v : ℝ} (h : |u| = |v|) :
    u = v ∨ u = -v := by
  rcases abs_eq_abs.mp h with h' | h'
  · exact Or.inl h'
  · exact Or.inr h'

theorem eq_or_eq_neg_of_cosh_eq_cosh {u v : ℝ} (h : Real.cosh u = Real.cosh v) :
    u = v ∨ u = -v :=
  eq_or_eq_neg_of_abs_eq_abs (cosh_eq_cosh_iff_abs_eq_abs.mp h)

theorem cosh_additive_global_sign_of_nonzero
    {a b : AdditiveCoordinate G}
    (hcosh : ∀ x : G, coshOfAdditive a x = coshOfAdditive b x)
    {x₀ : G} (ha₀ : a (Additive.ofMul x₀) ≠ 0) :
    (∀ x : G, b (Additive.ofMul x) = a (Additive.ofMul x)) ∨
      (∀ x : G, b (Additive.ofMul x) = -a (Additive.ofMul x)) := by
  let A : G → ℝ := fun x => a (Additive.ofMul x)
  let B : G → ℝ := fun x => b (Additive.ofMul x)
  have hpoint : ∀ x : G, A x = B x ∨ A x = -B x := by
    intro x
    exact eq_or_eq_neg_of_cosh_eq_cosh (by simpa [A, B, coshOfAdditive] using hcosh x)
  have hsame₀ : A x₀ = B x₀ ∨ A x₀ = -B x₀ := hpoint x₀
  rcases hsame₀ with hsame₀ | hopp₀
  · left
    intro y
    have hxy : A (x₀ * y) = B (x₀ * y) ∨ A (x₀ * y) = -B (x₀ * y) := hpoint (x₀ * y)
    rcases hxy with hxy | hxy
    · have hA : A (x₀ * y) = A x₀ + A y := by simp [A]
      have hB : B (x₀ * y) = B x₀ + B y := by simp [B]
      have hy : B y = A y := by nlinarith
      simpa [A, B] using hy
    · have hA : A (x₀ * y) = A x₀ + A y := by simp [A]
      have hB : B (x₀ * y) = B x₀ + B y := by simp [B]
      have hy : A y = -B y ∨ A y = B y := by
        rcases hpoint y with hy | hy
        · exact Or.inr hy
        · exact Or.inl hy
      rcases hy with hy | hy
      · exfalso
        have ha₀' : A x₀ ≠ 0 := by simpa [A] using ha₀
        have : A x₀ = 0 := by nlinarith
        exact ha₀' this
      · have hy' : B y = A y := by nlinarith
        simpa [A, B] using hy'
  · right
    intro y
    have hxy : A (x₀ * y) = B (x₀ * y) ∨ A (x₀ * y) = -B (x₀ * y) := hpoint (x₀ * y)
    rcases hxy with hxy | hxy
    · have hA : A (x₀ * y) = A x₀ + A y := by simp [A]
      have hB : B (x₀ * y) = B x₀ + B y := by simp [B]
      have hy : A y = B y ∨ A y = -B y := hpoint y
      rcases hy with hy | hy
      · exfalso
        have ha₀' : A x₀ ≠ 0 := by simpa [A] using ha₀
        have : A x₀ = 0 := by nlinarith
        exact ha₀' this
      · have hy' : B y = -A y := by nlinarith
        simpa [A, B] using hy'
    · have hA : A (x₀ * y) = A x₀ + A y := by simp [A]
      have hB : B (x₀ * y) = B x₀ + B y := by simp [B]
      have hy : B y = -A y := by nlinarith
      simpa [A, B] using hy

theorem cosh_additive_global_sign
    {a b : AdditiveCoordinate G}
    (hcosh : ∀ x : G, coshOfAdditive a x = coshOfAdditive b x) :
    (∀ x : G, b (Additive.ofMul x) = a (Additive.ofMul x)) ∨
      (∀ x : G, b (Additive.ofMul x) = -a (Additive.ofMul x)) := by
  by_cases hzero : ∀ x : G, a (Additive.ofMul x) = 0
  · left
    intro x
    have hx := eq_or_eq_neg_of_cosh_eq_cosh (by simpa [coshOfAdditive] using hcosh x)
    rcases hx with hx | hx
    · simpa [hzero x] using hx.symm
    · have : b (Additive.ofMul x) = 0 := by linarith [hzero x]
      simp [hzero x, this]
  · push_neg at hzero
    rcases hzero with ⟨x₀, hx₀⟩
    exact cosh_additive_global_sign_of_nonzero hcosh hx₀

end CalibrationBoundary
end Cost
end RecognitionPhysics.Derivation
