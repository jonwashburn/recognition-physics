import Mathlib

/-!
# What the far end can change

FarEndBlind requires two ways of reading a pair to give the same
count at this end. The resulting parallelogram identity includes
the count at zero.
-/

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Quantum.Adding

open ComplexConjugate

noncomputable def halfRoot : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)

theorem normSq_halfRoot : Complex.normSq halfRoot = 1 / 2 := by
  rw [halfRoot, Complex.normSq_ofReal, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]

section General

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

def FarEndBlind (q : V → ℝ) : Prop :=
  ∀ a b : V, q a + q b = q (halfRoot • (a + b)) + q (halfRoot • (a - b))

def CommonTurnUnseen (q : V → ℝ) : Prop :=
  ∀ u : ℂ, ‖u‖ = 1 → ∀ x : V, q (u • x) = q x

def NothingWrittenOnTheWay (q : V → ℝ) : Prop :=
  ∀ x y : V, q y ≠ 0 → ∃ z : ℂ, q (x + z • y) = 0

def IsAdding (q : V → ℝ) : Prop :=
  ∃ ℓ : V →ₗ[ℂ] ℂ, ∀ x, q x = Complex.normSq (ℓ x)

theorem parallelogram_shift {q : V → ℝ} (h : FarEndBlind q) (a b : V) :
    q (a + b) + q (a - b) = 2 * q a + 2 * q b - 2 * q 0 := by
  have hc : ∀ c : V, 2 * q (halfRoot • c) = q c + q 0 := by
    intro c
    have := h c 0
    rw [add_zero, sub_zero] at this
    linarith
  have h1 := hc (a + b)
  have h2 := hc (a - b)
  have h3 := h a b
  linarith

theorem count_neg_of_blind {q : V → ℝ} (h : FarEndBlind q) (x : V) : q (-x) = q x := by
  have := parallelogram_shift h 0 x
  rw [zero_add, zero_sub] at this
  linarith

theorem count_double_of_blind {q : V → ℝ} (h : FarEndBlind q) (x : V) : q (x + x) = 4 * q x - 3 * q 0 := by
  have := parallelogram_shift h x x
  rw [sub_self] at this
  linarith

theorem silent_of_blind {q : V → ℝ} (h : FarEndBlind q) (hnn : ∀ x, 0 ≤ q x) {v : V} (hv : q v = 0) : q 0 = 0 := by
  have h2 := count_double_of_blind h v
  have := hnn (v + v)
  have := hnn 0
  linarith

section Form

variable {q : V → ℝ}

noncomputable def form (q : V → ℝ) (x y : V) : ℝ := (q (x + y) - q (x - y)) / 4

def Parallelogram (q : V → ℝ) : Prop := ∀ a b : V, q (a + b) + q (a - b) = 2 * q a + 2 * q b

theorem parallelogram_of_blind (h : FarEndBlind q) (h0 : q 0 = 0) : Parallelogram q := by
  intro a b
  have := parallelogram_shift h a b
  rw [h0] at this
  linarith

variable (P : Parallelogram q) (h0 : q 0 = 0)
include P h0

theorem P_neg (x : V) : q (-x) = q x := by
  have := P 0 x
  rw [zero_add, zero_sub, h0] at this
  linarith

theorem form_self (x : V) : form q x x = q x := by
  have := P x x
  rw [sub_self, h0] at this
  unfold form
  rw [sub_self, h0]
  linarith

theorem form_symm (x y : V) : form q x y = form q y x := by
  unfold form
  rw [add_comm y x, ← neg_sub x y, P_neg P h0]

theorem form_neg_left (x z : V) : form q (-x) z = -form q x z := by
  unfold form
  have e1 : -x + z = -(x - z) := by abel
  have e2 : -x - z = -(x + z) := by abel
  rw [e1, e2, P_neg P h0, P_neg P h0]
  ring

theorem form_add_sub (x y z : V) : form q (x + y) z + form q (x - y) z = 2 * form q x z := by
  have A := P (x + z) y
  have B := P (x - z) y
  unfold form
  have e1 : x + z + y = x + y + z := by abel
  have e2 : x + z - y = x - y + z := by abel
  have e3 : x - z + y = x + y - z := by abel
  have e4 : x - z - y = x - y - z := by abel
  rw [e1, e2] at A
  rw [e3, e4] at B
  linarith

theorem form_add_left (x y z : V) : form q (x + y) z = form q x z + form q y z := by
  have h1 := form_add_sub P h0 x y z
  have h2 := form_add_sub P h0 y x z
  have e : y - x = -(x - y) := (neg_sub x y).symm
  rw [add_comm y x, e, form_neg_left P h0] at h2
  linarith

theorem form_add_right (x y z : V) : form q z (x + y) = form q z x + form q z y := by
  rw [form_symm P h0, form_add_left P h0, form_symm P h0 x, form_symm P h0 y]

theorem form_zero_left (z : V) : form q 0 z = 0 := by
  have := form_add_left P h0 0 0 z
  rw [add_zero] at this
  linarith

theorem abs_form_le (hnn : ∀ x, 0 ≤ q x) (x y : V) : |form q x y| ≤ (q x + q y) / 2 := by
  have := P x y
  have h1 := hnn (x + y)
  have h2 := hnn (x - y)
  unfold form
  rw [abs_le]
  constructor <;> linarith

end Form

theorem count_of_common_weight {q : V → ℝ} (hT : CommonTurnUnseen q) (w : ℂ) (x : V) :
    q (w • x) = q (((‖w‖ : ℝ) : ℂ) • x) := by
  by_cases hw : w = 0
  · subst hw
    simp
  · have hn : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hw
    have hu : ‖w / (‖w‖ : ℂ)‖ = 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm, div_self (norm_ne_zero_iff.mpr hw)]
    have : w • x = (w / (‖w‖ : ℂ)) • ((‖w‖ : ℂ) • x) := by
      rw [smul_smul, div_mul_cancel₀ w hn]
    rw [this, hT _ hu]

theorem additive_bounded_linear (f : ℝ → ℝ) (hadd : ∀ r s, f (r + s) = f r + f s) (M : ℝ)
    (hM : ∀ r, |r| ≤ 1 → |f r| ≤ M) (r : ℝ) : f r = r * f 1 := by
  let g : ℝ →+ ℝ :=
    { toFun := fun r => f r - r * f 1
      map_zero' := by
        have := hadd 0 0
        simp only [add_zero] at this
        simp only [zero_mul, sub_zero]
        linarith
      map_add' := by
        intro a b
        simp only [hadd]
        ring }
  have hg : ∀ r, g r = f r - r * f 1 := fun _ => rfl
  have hg1 : g 1 = 0 := by rw [hg]; ring
  have hgint : ∀ k : ℤ, g k = 0 := by
    intro k
    have : ((k : ℝ)) = k • (1 : ℝ) := by simp
    rw [this, map_zsmul, hg1, smul_zero]
  have hbd : ∀ d, 0 ≤ d → d < 1 → |g d| ≤ M + |f 1| := by
    intro d hd0 hd1
    rw [hg]
    have hd : |d| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    calc |f d - d * f 1| ≤ |f d| + |d * f 1| := abs_sub _ _
      _ ≤ M + 1 * |f 1| := by
          rw [abs_mul]
          gcongr
          · exact hM d hd
      _ = M + |f 1| := by ring
  have hmult : ∀ n : ℕ, |(n : ℝ) * g r| ≤ M + |f 1| := by
    intro n
    set k : ℤ := Int.floor ((n : ℝ) * r)
    have hsplit : (n : ℝ) * r = ((n : ℝ) * r - k) + k := by ring
    have hgn : g ((n : ℝ) * r) = (n : ℝ) * g r := by
      have : ((n : ℝ) * r) = n • r := by simp
      rw [this, map_nsmul, nsmul_eq_mul]
    have : (n : ℝ) * g r = g ((n : ℝ) * r - k) := by
      rw [← hgn, hsplit, map_add, hgint, add_zero]
      congr 1
      ring
    rw [this]
    apply hbd
    · have := Int.floor_le ((n : ℝ) * r)
      linarith
    · have := Int.lt_floor_add_one ((n : ℝ) * r)
      linarith
  have hzero : g r = 0 := by
    by_contra hne
    have hpos : 0 < |g r| := abs_pos.mpr hne
    obtain ⟨n, hn⟩ := exists_nat_gt ((M + |f 1|) / |g r|)
    have h1 := hmult n
    rw [abs_mul, Nat.abs_cast] at h1
    rw [div_lt_iff₀ hpos] at hn
    linarith
  rw [hg] at hzero
  linarith

section Turn

variable {q : V → ℝ} (P : Parallelogram q) (h0 : q 0 = 0) (hT : CommonTurnUnseen q) (hnn : ∀ x, 0 ≤ q x)
include P h0 hT hnn

theorem line_count_add (x : V) {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) :
    q (((Real.sqrt (t + u) : ℝ) : ℂ) • x) = q (((Real.sqrt t : ℝ) : ℂ) • x) + q (((Real.sqrt u : ℝ) : ℂ) • x) := by
  have hP := P (((Real.sqrt t : ℝ) : ℂ) • x) ((((Real.sqrt u : ℝ) : ℂ) * Complex.I) • x)
  rw [← add_smul, ← sub_smul] at hP
  have hn1 : ‖((Real.sqrt t : ℝ) : ℂ) + ((Real.sqrt u : ℝ) : ℂ) * Complex.I‖ = Real.sqrt (t + u) := by
    rw [← Real.sqrt_sq (norm_nonneg _), Complex.sq_norm, Complex.normSq_add_mul_I, Real.sq_sqrt ht, Real.sq_sqrt hu]
  have hn2 : ‖((Real.sqrt t : ℝ) : ℂ) - ((Real.sqrt u : ℝ) : ℂ) * Complex.I‖ = Real.sqrt (t + u) := by
    have : ((Real.sqrt t : ℝ) : ℂ) - ((Real.sqrt u : ℝ) : ℂ) * Complex.I =
        ((Real.sqrt t : ℝ) : ℂ) + ((-Real.sqrt u : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, ← Real.sqrt_sq (norm_nonneg _), Complex.sq_norm, Complex.normSq_add_mul_I, Real.sq_sqrt ht, neg_sq,
      Real.sq_sqrt hu]
  have hn3 : ‖((Real.sqrt u : ℝ) : ℂ) * Complex.I‖ = Real.sqrt u := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [count_of_common_weight hT _ x, hn1, count_of_common_weight hT
    (((Real.sqrt t : ℝ) : ℂ) - ((Real.sqrt u : ℝ) : ℂ) * Complex.I) x, hn2,
    count_of_common_weight hT (((Real.sqrt u : ℝ) : ℂ) * Complex.I) x, hn3] at hP
  linarith

theorem count_smul_le (x : V) {r : ℝ} (hr : |r| ≤ 1) : q ((r : ℂ) • x) ≤ q x := by
  rw [count_of_common_weight hT, Complex.norm_real, Real.norm_eq_abs]
  have ht : 0 ≤ r ^ 2 := sq_nonneg r
  have hu : 0 ≤ 1 - r ^ 2 := by nlinarith [abs_nonneg r, sq_abs r]
  have := line_count_add P h0 hT hnn x ht hu
  rw [show r ^ 2 + (1 - r ^ 2) = 1 by ring, Real.sqrt_one, Real.sqrt_sq_eq_abs] at this
  rw [Complex.ofReal_one, one_smul] at this
  have := hnn (((Real.sqrt (1 - r ^ 2) : ℝ) : ℂ) • x)
  linarith

theorem form_smul_left (r : ℝ) (x y : V) : form q ((r : ℂ) • x) y = r * form q x y := by
  have := additive_bounded_linear (fun s => form q ((s : ℂ) • x) y)
    (fun s t => by
      simp only
      rw [Complex.ofReal_add, add_smul, form_add_left P h0])
    ((q x + q y) / 2)
    (fun s hs => by
      simp only
      have h1 := abs_form_le P h0 hnn ((s : ℂ) • x) y
      have h2 := count_smul_le P h0 hT hnn x hs
      linarith)
    r
  simp only [Complex.ofReal_one, one_smul] at this
  exact this

theorem form_smul_right (r : ℝ) (x y : V) : form q x ((r : ℂ) • y) = r * form q x y := by
  rw [form_symm P h0, form_smul_left P h0 hT hnn, form_symm P h0]

theorem form_turn (x y : V) : form q (Complex.I • x) (Complex.I • y) = form q x y := by
  unfold form
  rw [← smul_add, ← smul_sub, hT _ Complex.norm_I, hT _ Complex.norm_I]

theorem form_I_self (y : V) : form q y (Complex.I • y) = 0 := by
  have h1 := form_turn P h0 hT hnn y (Complex.I • y)
  rw [smul_smul, Complex.I_mul_I, neg_one_smul] at h1
  have h2 : form q (Complex.I • y) (-y) = -form q (Complex.I • y) y := by
    rw [form_symm P h0, form_neg_left P h0, form_symm P h0]
  rw [h2, form_symm P h0 (Complex.I • y) y] at h1
  linarith

theorem form_right_I (x y : V) : form q y (Complex.I • x) = -form q (Complex.I • y) x := by
  have h1 := form_turn P h0 hT hnn y (Complex.I • x)
  rw [smul_smul, Complex.I_mul_I, neg_one_smul] at h1
  rw [← h1, form_symm P h0, form_neg_left P h0, form_symm P h0]

theorem form_eq_zero_of_count_zero {v : V} (hv : q v = 0) (u : V) : form q v u = 0 := by
  set c := form q v u
  set d := q u
  have hd : 0 ≤ d := hnn u
  have hexp : ∀ r : ℝ, q (v + (r : ℂ) • u) = 2 * r * c + r ^ 2 * d := by
    intro r
    rw [← form_self P h0, form_add_left P h0, form_add_right P h0, form_add_right P h0, form_smul_left P h0 hT hnn,
      form_smul_left P h0 hT hnn, form_smul_right P h0 hT hnn, form_smul_right P h0 hT hnn, form_self P h0 v,
      form_self P h0 u, form_symm P h0 u v, hv]
    ring
  set r : ℝ := -c / (d + 1)
  have h1 := hnn (v + (r : ℂ) • u)
  rw [hexp] at h1
  have hd1 : 0 < d + 1 := by linarith
  have key : (2 * r * c + r ^ 2 * d) * (d + 1) ^ 2 = -(c ^ 2 * (d + 2)) := by
    simp only [r]
    field_simp
    ring
  have : 0 ≤ -(c ^ 2 * (d + 2)) := by
    rw [← key]
    positivity
  nlinarith [sq_nonneg c]

theorem count_is_a_form :
    (∀ x, form q x x = q x) ∧ (∀ x y, form q x y = form q y x) ∧
      (∀ x y z, form q (x + y) z = form q x z + form q y z) ∧
      (∀ (r : ℝ) x y, form q ((r : ℂ) • x) y = r * form q x y) ∧
      (∀ x y, form q (Complex.I • x) (Complex.I • y) = form q x y) ∧
      (∀ v, q v = 0 → ∀ u, form q v u = 0) :=
  ⟨form_self P h0, form_symm P h0, form_add_left P h0, form_smul_left P h0 hT hnn, form_turn P h0 hT hnn,
    fun _ hv u => form_eq_zero_of_count_zero P h0 hT hnn hv u⟩

end Turn

section Main

variable {q : V → ℝ} (P : Parallelogram q) (h0 : q 0 = 0) (hT : CommonTurnUnseen q) (hnn : ∀ x, 0 ≤ q x)
include P h0 hT hnn

noncomputable def readOf (q : V → ℝ) (y x : V) : ℂ :=
  ((form q y x : ℂ) + (form q (Complex.I • y) x : ℂ) * Complex.I) / ((Real.sqrt (q y) : ℝ) : ℂ)

theorem readOf_add (y x x' : V) : readOf q y (x + x') = readOf q y x + readOf q y x' := by
  unfold readOf
  rw [form_add_right P h0, form_add_right P h0]
  push_cast
  ring

theorem readOf_smul (y : V) (c : ℂ) (x : V) : readOf q y (c • x) = c * readOf q y x := by
  have hc : c • x = (c.re : ℂ) • x + (c.im : ℂ) • (Complex.I • x) := by
    rw [smul_smul, ← add_smul]
    congr 1
    exact (Complex.re_add_im c).symm
  unfold readOf
  rw [hc, form_add_right P h0, form_add_right P h0, form_smul_right P h0 hT hnn, form_smul_right P h0 hT hnn,
    form_smul_right P h0 hT hnn, form_smul_right P h0 hT hnn, form_right_I P h0 hT hnn x y,
    form_right_I P h0 hT hnn x (Complex.I • y), smul_smul, Complex.I_mul_I, neg_one_smul, form_neg_left P h0]
  conv_rhs => rw [← Complex.re_add_im c]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

noncomputable def readMap (y : V) : V →ₗ[ℂ] ℂ where
  toFun := readOf q y
  map_add' := readOf_add P h0 hT hnn y
  map_smul' := readOf_smul P h0 hT hnn y

theorem count_eq_normSq_read (hW : NothingWrittenOnTheWay q) {y : V} (hy : q y ≠ 0) (x : V) :
    q x = Complex.normSq (readOf q y x) := by
  obtain ⟨z, hz⟩ := hW x y hy
  have hypos : 0 < q y := lt_of_le_of_ne (hnn y) (Ne.symm hy)
  set a := z.re
  set b := z.im
  have hzs : z • y = (a : ℂ) • y + (b : ℂ) • (Complex.I • y) := by
    rw [smul_smul, ← add_smul]
    congr 1
    exact (Complex.re_add_im z).symm
  have hv : ∀ u, form q x u + a * form q y u + b * form q (Complex.I • y) u = 0 := by
    intro u
    have := form_eq_zero_of_count_zero P h0 hT hnn hz u
    rw [hzs, form_add_left P h0, form_add_left P h0, form_smul_left P h0 hT hnn, form_smul_left P h0 hT hnn] at this
    linarith
  have hIy : form q (Complex.I • y) (Complex.I • y) = q y := by
    rw [form_self P h0, hT _ Complex.norm_I]
  have hyIy : form q (Complex.I • y) y = 0 := by
    rw [form_symm P h0]
    exact form_I_self P h0 hT hnn y
  have e1 : form q y x = -a * q y := by
    have := hv y
    rw [form_self P h0, hyIy, form_symm P h0 x y] at this
    linarith
  have e2 : form q (Complex.I • y) x = -b * q y := by
    have := hv (Complex.I • y)
    rw [hIy, form_I_self P h0 hT hnn y, form_symm P h0 x] at this
    linarith
  have e3 : q x = (a ^ 2 + b ^ 2) * q y := by
    have := hv x
    rw [form_self P h0, e1, e2] at this
    linear_combination this
  unfold readOf
  rw [e1, e2, Complex.normSq_div, Complex.normSq_ofReal, Real.mul_self_sqrt (hnn y)]
  rw [show ((-a * q y : ℝ) : ℂ) + ((-b * q y : ℝ) : ℂ) * Complex.I = (((-a * q y : ℝ)) : ℂ) + ((-b * q y : ℝ)) * Complex.I
    from rfl, Complex.normSq_add_mul_I, e3]
  rw [eq_div_iff hy]
  ring

end Main

theorem count_is_the_square_of_a_sum {q : V → ℝ} (hnn : ∀ x, 0 ≤ q x) (hF : FarEndBlind q) (hT : CommonTurnUnseen q)
    (hW : NothingWrittenOnTheWay q) : IsAdding q := by
  by_cases hall : ∀ y, q y = 0
  · exact ⟨0, fun x => by simp [hall x]⟩
  · push_neg at hall
    obtain ⟨y, hy⟩ := hall
    obtain ⟨z, hz⟩ := hW 0 y hy
    have h0 : q 0 = 0 := silent_of_blind hF hnn hz
    have P := parallelogram_of_blind hF h0
    exact ⟨readMap P h0 hT hnn y, fun x => count_eq_normSq_read P h0 hT hnn hW hy x⟩

theorem adding_meets_the_premises (ℓ : V →ₗ[ℂ] ℂ) :
    let q : V → ℝ := fun x => Complex.normSq (ℓ x)
    (∀ x, 0 ≤ q x) ∧ FarEndBlind q ∧ CommonTurnUnseen q ∧ NothingWrittenOnTheWay q := by
  intro q
  refine ⟨fun x => Complex.normSq_nonneg _, ?_, ?_, ?_⟩
  · intro a b
    simp only [q, map_smul, map_add, map_sub, smul_eq_mul, Complex.normSq_mul, normSq_halfRoot]
    rw [Complex.normSq_add, Complex.normSq_sub]
    ring
  · intro u hu x
    simp only [q, map_smul, smul_eq_mul, Complex.normSq_mul, Complex.normSq_eq_norm_sq u, hu]
    ring
  · intro x y hy
    have hly : ℓ y ≠ 0 := by
      intro h
      apply hy
      simp [q, h]
    refine ⟨-(ℓ x / ℓ y), ?_⟩
    simp only [q, map_add, map_smul, smul_eq_mul]
    rw [neg_mul, div_mul_cancel₀ _ hly, add_neg_cancel, Complex.normSq_zero]

theorem adding_iff {q : V → ℝ} :
    ((∀ x, 0 ≤ q x) ∧ FarEndBlind q ∧ CommonTurnUnseen q ∧ NothingWrittenOnTheWay q) ↔ IsAdding q := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact count_is_the_square_of_a_sum h1 h2 h3 h4
  · rintro ⟨ℓ, hℓ⟩
    have hq : q = fun x => Complex.normSq (ℓ x) := funext hℓ
    subst hq
    exact adding_meets_the_premises ℓ

theorem far_end_moves_the_count_of_non_adding {q : V → ℝ} (hnn : ∀ x, 0 ≤ q x) (hT : CommonTurnUnseen q)
    (hW : NothingWrittenOnTheWay q) (hna : ¬ IsAdding q) :
    ∃ a b : V, q a + q b ≠ q (halfRoot • (a + b)) + q (halfRoot • (a - b)) := by
  by_contra hcon
  push_neg at hcon
  exact hna (count_is_the_square_of_a_sum hnn hcon hT hW)

end General

theorem count_is_the_square_of_a_sum_pi {n : ℕ} {q : (Fin n → ℂ) → ℝ} (hnn : ∀ x, 0 ≤ q x) (hF : FarEndBlind q)
    (hT : CommonTurnUnseen q) (hW : NothingWrittenOnTheWay q) :
    ∃ w : Fin n → ℂ, ∀ x, q x = Complex.normSq (∑ h, w h * x h) := by
  obtain ⟨ℓ, hℓ⟩ := count_is_the_square_of_a_sum hnn hF hT hW
  refine ⟨fun h => ℓ (fun j => if h = j then 1 else 0), fun x => ?_⟩
  rw [hℓ x, LinearMap.pi_apply_eq_sum_univ ℓ x]
  simp only [smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl (fun h _ => mul_comm _ _)

section Needed

def sum2 (x : Fin 2 → ℂ) : ℂ := x 0 + x 1

def first : Fin 2 → ℂ := ![1, 0]

theorem sum2_add (x y : Fin 2 → ℂ) : sum2 (x + y) = sum2 x + sum2 y := by
  simp only [sum2, Pi.add_apply]; ring

theorem sum2_sub (x y : Fin 2 → ℂ) : sum2 (x - y) = sum2 x - sum2 y := by
  simp only [sum2, Pi.sub_apply]; ring

theorem sum2_smul (c : ℂ) (x : Fin 2 → ℂ) : sum2 (c • x) = c * sum2 x := by
  simp only [sum2, Pi.smul_apply, smul_eq_mul]; ring

theorem sum2_first : sum2 first = 1 := by simp [sum2, first]

theorem adding_count_double {V : Type*} [AddCommGroup V] [Module ℂ V] {q : V → ℝ} (h : IsAdding q) (x : V) :
    q ((2 : ℂ) • x) = 4 * q x := by
  obtain ⟨ℓ, hℓ⟩ := h
  rw [hℓ, hℓ, map_smul, smul_eq_mul, Complex.normSq_mul]
  norm_num [Complex.normSq_apply]

noncomputable def quartic (x : Fin 2 → ℂ) : ℝ := Complex.normSq (sum2 x ^ 2)

theorem quartic_turn : CommonTurnUnseen quartic := by
  intro u hu x
  simp only [quartic, sum2_smul, mul_pow, Complex.normSq_mul, map_pow, Complex.normSq_eq_norm_sq u, hu]
  ring

theorem quartic_nothing_written : NothingWrittenOnTheWay quartic := by
  intro x y hy
  have hs : sum2 y ≠ 0 := by
    intro h
    apply hy
    simp [quartic, h]
  refine ⟨-(sum2 x / sum2 y), ?_⟩
  simp only [quartic, sum2_add, sum2_smul]
  rw [neg_mul, div_mul_cancel₀ _ hs, add_neg_cancel]
  simp

theorem quartic_not_blind : ¬ FarEndBlind quartic := by
  intro h
  have := h first 0
  simp only [add_zero, sub_zero, quartic, sum2_smul, sum2_first, mul_one] at this
  have h0 : sum2 (0 : Fin 2 → ℂ) = 0 := by simp [sum2]
  rw [h0] at this
  simp only [map_pow, normSq_halfRoot] at this
  norm_num at this

theorem quartic_not_adding : ¬ IsAdding quartic := by
  intro h
  have := adding_count_double h first
  simp only [quartic, sum2_smul, sum2_first] at this
  norm_num [Complex.normSq_apply] at this

noncomputable def realPart (x : Fin 2 → ℂ) : ℝ := (sum2 x).re ^ 2

theorem realPart_blind : FarEndBlind realPart := by
  intro a b
  simp only [realPart, sum2_smul, sum2_add, sum2_sub, halfRoot, Complex.re_ofReal_mul, Complex.add_re, Complex.sub_re]
  have h2 : ((Real.sqrt 2)⁻¹) ^ 2 = (1 / 2 : ℝ) := by
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
  have e : ∀ s : ℝ, ((Real.sqrt 2)⁻¹ * s) ^ 2 = s ^ 2 / 2 := by
    intro s
    rw [mul_pow, h2]
    ring
  rw [e, e]
  ring

theorem realPart_nothing_written : NothingWrittenOnTheWay realPart := by
  intro x y hy
  have hs : (sum2 y).re ≠ 0 := by
    intro h
    apply hy
    simp [realPart, h]
  refine ⟨((-((sum2 x).re / (sum2 y).re) : ℝ) : ℂ), ?_⟩
  simp only [realPart, sum2_add, sum2_smul, Complex.add_re, Complex.re_ofReal_mul]
  rw [neg_mul, div_mul_cancel₀ _ hs, add_neg_cancel]
  ring

theorem realPart_turn_seen : ¬ CommonTurnUnseen realPart := by
  intro h
  have := h Complex.I Complex.norm_I first
  simp [realPart, sum2_smul, sum2_first] at this

theorem realPart_not_adding : ¬ IsAdding realPart := by
  rintro ⟨ℓ, hℓ⟩
  have h1 := hℓ first
  have h2 := hℓ (Complex.I • first)
  rw [map_smul, smul_eq_mul, Complex.normSq_mul, Complex.normSq_I, one_mul, ← h1] at h2
  simp [realPart, sum2_smul, sum2_first] at h2

noncomputable def twoRecords (x : Fin 2 → ℂ) : ℝ := Complex.normSq (x 0) + Complex.normSq (x 1)

theorem twoRecords_blind : FarEndBlind twoRecords := by
  intro a b
  simp only [twoRecords, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, Complex.normSq_mul, normSq_halfRoot]
  rw [Complex.normSq_add, Complex.normSq_sub, Complex.normSq_add, Complex.normSq_sub]
  ring

theorem twoRecords_turn : CommonTurnUnseen twoRecords := by
  intro u hu x
  simp only [twoRecords, Pi.smul_apply, smul_eq_mul, Complex.normSq_mul, Complex.normSq_eq_norm_sq u, hu]
  ring

theorem twoRecords_written : ¬ NothingWrittenOnTheWay twoRecords := by
  intro h
  obtain ⟨z, hz⟩ := h ![1, 0] ![0, 1] (by simp [twoRecords])
  simp [twoRecords] at hz
  linarith [Complex.normSq_nonneg z]

theorem twoRecords_not_adding : ¬ IsAdding twoRecords := by
  rintro ⟨ℓ, hℓ⟩
  set w0 := ℓ ![1, 0]
  set w1 := ℓ ![0, 1]
  have hx : (![w1, -w0] : Fin 2 → ℂ) = w1 • ![1, 0] + (-w0) • ![0, 1] := by
    ext i
    fin_cases i <;> simp
  have hl : ℓ ![w1, -w0] = 0 := by
    rw [hx, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  have hq := hℓ ![w1, -w0]
  rw [hl, Complex.normSq_zero] at hq
  simp only [twoRecords, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.normSq_neg] at hq
  have hw1 : Complex.normSq w1 = 0 := by linarith [Complex.normSq_nonneg w1, Complex.normSq_nonneg w0]
  have hw0 : Complex.normSq w0 = 0 := by linarith [Complex.normSq_nonneg w1, Complex.normSq_nonneg w0]
  have h1 := hℓ ![1, 0]
  rw [← show w0 = ℓ ![1, 0] from rfl, hw0] at h1
  simp [twoRecords] at h1

end Needed

end RecognitionPhysics.Derivation.Quantum.Adding
