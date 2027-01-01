import Mathlib
import RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum.FourStateDispersion

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum

noncomputable section

def restSeq (x : ℝ) : ℕ → ℝ
  | 0 => 1 / x
  | 1 => 4 / x ^ 2
  | (n + 2) => (4 * restSeq x (n + 1) + restSeq x n) / x

def restQ (x : ℝ) : ℝ := Real.sqrt (4 + x)
def restRootA (x : ℝ) : ℝ := (2 + restQ x) / x
def restRootB (x : ℝ) : ℝ := (2 - restQ x) / x
def restWeightA (x : ℝ) : ℝ := (2 + restQ x) / (2 * restQ x * x)
def restWeightB (x : ℝ) : ℝ := (restQ x - 2) / (2 * restQ x * x)

theorem restQ_sq (x : ℝ) (hx : 0 < x) : restQ x ^ 2 = 4 + x := Real.sq_sqrt (by linarith)

theorem restQ_gt (x : ℝ) (hx : 0 < x) : 2 < restQ x := by
  have h := restQ_sq x hx
  have h0 : 0 ≤ restQ x := Real.sqrt_nonneg _
  nlinarith

theorem rest_weights (x : ℝ) (hx : 0 < x) :
    0 < restRootA x ∧ restRootB x < 0 ∧ 0 < restWeightA x ∧ 0 < restWeightB x := by
  have hq := restQ_gt x hx
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold restRootA; exact div_pos (by linarith) hx
  · unfold restRootB; exact div_neg_of_neg_of_pos (by linarith) hx
  · unfold restWeightA; exact div_pos (by linarith) (by positivity)
  · unfold restWeightB; exact div_pos (by linarith) (by positivity)

theorem rest_char_a (x : ℝ) (hx : 0 < x) : x * restRootA x ^ 2 = 4 * restRootA x + 1 := by
  have h := restQ_sq x hx
  have hx0 : x ≠ 0 := hx.ne'
  have e : x * restRootA x ^ 2 - 4 * restRootA x - 1 = ((2 + restQ x) ^ 2 - 4 * (2 + restQ x) - x) / x := by
    unfold restRootA
    field_simp
  have e2 : (2 + restQ x) ^ 2 - 4 * (2 + restQ x) - x = 0 := by linear_combination h
  rw [e2, zero_div] at e
  linarith

theorem rest_char_b (x : ℝ) (hx : 0 < x) : x * restRootB x ^ 2 = 4 * restRootB x + 1 := by
  have h := restQ_sq x hx
  have hx0 : x ≠ 0 := hx.ne'
  have e : x * restRootB x ^ 2 - 4 * restRootB x - 1 = ((2 - restQ x) ^ 2 - 4 * (2 - restQ x) - x) / x := by
    unfold restRootB
    field_simp
  have e2 : (2 - restQ x) ^ 2 - 4 * (2 - restQ x) - x = 0 := by linear_combination h
  rw [e2, zero_div] at e
  linarith

theorem restSeq_closed (x : ℝ) (hx : 0 < x) :
    ∀ n : ℕ, restSeq x n = restWeightA x * restRootA x ^ n + restWeightB x * restRootB x ^ n := by
  have hq := restQ_gt x hx
  have hq0 : restQ x ≠ 0 := by linarith
  have hx0 : x ≠ 0 := hx.ne'
  have ha := rest_char_a x hx
  have hb := rest_char_b x hx
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | k
    · show 1 / x = restWeightA x * restRootA x ^ 0 + restWeightB x * restRootB x ^ 0
      unfold restWeightA restWeightB
      field_simp; ring
    · show 4 / x ^ 2 = restWeightA x * restRootA x ^ 1 + restWeightB x * restRootB x ^ 1
      unfold restWeightA restWeightB restRootA restRootB
      field_simp; ring
    · have h1 := ih (k + 1) (by omega)
      have h0 := ih k (by omega)
      show (4 * restSeq x (k + 1) + restSeq x k) / x =
        restWeightA x * restRootA x ^ (k + 2) + restWeightB x * restRootB x ^ (k + 2)
      rw [h1, h0]
      have ea : restRootA x ^ (k + 2) = (4 * restRootA x ^ (k + 1) + restRootA x ^ k) / x := by
        rw [eq_div_iff hx0]
        have : restRootA x ^ (k + 2) * x = restRootA x ^ k * (x * restRootA x ^ 2) := by ring
        rw [this, ha]
        ring
      have eb : restRootB x ^ (k + 2) = (4 * restRootB x ^ (k + 1) + restRootB x ^ k) / x := by
        rw [eq_div_iff hx0]
        have : restRootB x ^ (k + 2) * x = restRootB x ^ k * (x * restRootB x ^ 2) := by ring
        rw [this, hb]
        ring
      rw [ea, eb]
      field_simp; ring

def restConv (x : ℝ) (f : ℕ → ℝ) (t : ℕ) : ℝ := ∑ s ∈ Finset.range (t + 1), restSeq x (t - s) * f s

theorem restSeq_rec (x : ℝ) (hx : x ≠ 0) (n : ℕ) :
    x * restSeq x (n + 2) - 4 * restSeq x (n + 1) - restSeq x n = 0 := by
  have e : restSeq x (n + 2) = (4 * restSeq x (n + 1) + restSeq x n) / x := rfl
  rw [e, mul_div_cancel₀ _ hx]
  ring

theorem restSeq_zero (x : ℝ) : restSeq x 0 = 1 / x := rfl
theorem restSeq_one (x : ℝ) : restSeq x 1 = 4 / x ^ 2 := rfl

theorem restConv_solves (x : ℝ) (hx : x ≠ 0) (f : ℕ → ℝ) :
    x * restConv x f 0 = f 0 ∧ x * restConv x f 1 - 4 * restConv x f 0 = f 1 ∧
      ∀ t : ℕ, x * restConv x f (t + 2) - 4 * restConv x f (t + 1) - restConv x f t = f (t + 2) := by
  refine ⟨?_, ?_, fun t => ?_⟩
  · simp only [restConv, zero_add, Finset.sum_range_one, Nat.sub_self, restSeq_zero]
    field_simp
  · simp only [restConv, Finset.sum_range_succ, Finset.sum_range_zero, restSeq_zero, restSeq_one, Nat.sub_self,
      show (1 : ℕ) - 0 = 1 from rfl, show (0 : ℕ) - 0 = 0 from rfl, zero_add]
    field_simp
    ring
  · have hsplit2 : restConv x f (t + 2) = ∑ s ∈ Finset.range (t + 1), restSeq x (t + 2 - s) * f s +
        restSeq x 1 * f (t + 1) + restSeq x 0 * f (t + 2) := by
      unfold restConv
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      congr 2
      · congr 1
        rw [show t + 2 - (t + 1) = 1 by omega]
      · rw [show t + 2 - (t + 2) = 0 by omega]
    have hsplit1 : restConv x f (t + 1) = ∑ s ∈ Finset.range (t + 1), restSeq x (t + 1 - s) * f s +
        restSeq x 0 * f (t + 1) := by
      unfold restConv
      rw [Finset.sum_range_succ]
      congr 2
      rw [show t + 1 - (t + 1) = 0 by omega]
    have hbulk : x * ∑ s ∈ Finset.range (t + 1), restSeq x (t + 2 - s) * f s -
        4 * ∑ s ∈ Finset.range (t + 1), restSeq x (t + 1 - s) * f s -
          ∑ s ∈ Finset.range (t + 1), restSeq x (t - s) * f s = 0 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero (fun s hs => ?_)
      have hst : s ≤ t := Nat.lt_succ_iff.1 (Finset.mem_range.1 hs)
      rw [show t + 2 - s = (t - s) + 2 by omega, show t + 1 - s = (t - s) + 1 by omega]
      have := restSeq_rec x hx (t - s)
      linear_combination f s * this
    have hconv : restConv x f t = ∑ s ∈ Finset.range (t + 1), restSeq x (t - s) * f s := rfl
    rw [hsplit2, hsplit1, hconv, restSeq_zero, restSeq_one]
    have hb := hbulk
    field_simp
    field_simp at hb
    linear_combination x * hb

theorem restChain_unique (x : ℝ) (hx : x ≠ 0) (f c : ℕ → ℝ) (h0 : x * c 0 = f 0) (h1 : x * c 1 - 4 * c 0 = f 1)
    (h2 : ∀ t : ℕ, x * c (t + 2) - 4 * c (t + 1) - c t = f (t + 2)) : ∀ t : ℕ, c t = restConv x f t := by
  obtain ⟨g0, g1, g2⟩ := restConv_solves x hx f
  have key : ∀ t : ℕ, c t = restConv x f t ∧ c (t + 1) = restConv x f (t + 1) := by
    intro t
    induction t with
    | zero =>
      have e0 : c 0 = restConv x f 0 := mul_left_cancel₀ hx (h0.trans g0.symm)
      refine ⟨e0, ?_⟩
      have : x * c 1 = x * restConv x f 1 := by rw [e0] at h1; linarith
      exact mul_left_cancel₀ hx this
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have a := h2 n
      have b := g2 n
      rw [ih.1, ih.2] at a
      have : x * c (n + 2) = x * restConv x f (n + 2) := by linarith
      exact mul_left_cancel₀ hx this
  exact fun t => (key t).1

def restModeA (x : ℝ) (S : Finset ℕ) (v : ℕ → ℝ) : ℝ := Real.sqrt (restWeightA x) * ∑ i ∈ S, v i * restRootA x ^ i

def restModeB (x : ℝ) (S : Finset ℕ) (v : ℕ → ℝ) : ℝ := Real.sqrt (restWeightB x) * ∑ i ∈ S, v i * restRootB x ^ i

theorem rest_hankel_shift (x : ℝ) (hx : 0 < x) (d : ℕ) (S S' : Finset ℕ) (v w : ℕ → ℝ) :
    ∑ i ∈ S, ∑ j ∈ S', v i * w j * restSeq x (i + j + d) =
      restWeightA x * restRootA x ^ d * ((∑ i ∈ S, v i * restRootA x ^ i) * (∑ j ∈ S', w j * restRootA x ^ j)) +
        restWeightB x * restRootB x ^ d * ((∑ i ∈ S, v i * restRootB x ^ i) * (∑ j ∈ S', w j * restRootB x ^ j)) := by
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [restSeq_closed x hx, pow_add, pow_add, pow_add, pow_add]
  ring

theorem rest_gram (x : ℝ) (hx : 0 < x) (S S' : Finset ℕ) (v w : ℕ → ℝ) (c₁ c₂ : ℝ) :
    restWeightA x * c₁ * ((∑ i ∈ S, v i * restRootA x ^ i) * (∑ j ∈ S', w j * restRootA x ^ j)) +
        restWeightB x * c₂ * ((∑ i ∈ S, v i * restRootB x ^ i) * (∑ j ∈ S', w j * restRootB x ^ j)) =
      c₁ * (restModeA x S v * restModeA x S' w) + c₂ * (restModeB x S v * restModeB x S' w) := by
  obtain ⟨-, -, hA, hB⟩ := rest_weights x hx
  have sA : Real.sqrt (restWeightA x) * Real.sqrt (restWeightA x) = restWeightA x := Real.mul_self_sqrt hA.le
  have sB : Real.sqrt (restWeightB x) * Real.sqrt (restWeightB x) = restWeightB x := Real.mul_self_sqrt hB.le
  rw [show c₁ * (restModeA x S v * restModeA x S' w) = (Real.sqrt (restWeightA x) * Real.sqrt (restWeightA x)) * c₁ *
      ((∑ i ∈ S, v i * restRootA x ^ i) * (∑ j ∈ S', w j * restRootA x ^ j)) by unfold restModeA; ring,
    show c₂ * (restModeB x S v * restModeB x S' w) = (Real.sqrt (restWeightB x) * Real.sqrt (restWeightB x)) * c₂ *
      ((∑ i ∈ S, v i * restRootB x ^ i) * (∑ j ∈ S', w j * restRootB x ^ j)) by unfold restModeB; ring, sA, sB]

theorem rest_form_is_gram (x : ℝ) (hx : 0 < x) (S S' : Finset ℕ) (v w : ℕ → ℝ) :
    ∑ i ∈ S, ∑ j ∈ S', v i * w j * restSeq x (i + j) =
      restModeA x S v * restModeA x S' w + restModeB x S v * restModeB x S' w := by
  have h := rest_hankel_shift x hx 0 S S' v w
  simp only [add_zero, pow_zero, mul_one] at h
  rw [h]
  have g := rest_gram x hx S S' v w 1 1
  simp only [mul_one, one_mul] at g
  exact g

theorem rest_transfer_is_diag (x : ℝ) (hx : 0 < x) (S S' : Finset ℕ) (v w : ℕ → ℝ) :
    ∑ i ∈ S, ∑ j ∈ S', v i * w j * restSeq x (i + j + 2) =
      restRootA x ^ 2 * (restModeA x S v * restModeA x S' w) + restRootB x ^ 2 * (restModeB x S v * restModeB x S' w) := by
  rw [rest_hankel_shift x hx 2 S S' v w]
  exact rest_gram x hx S S' v w _ _

theorem restRootA_le_one_iff (x : ℝ) (hx : 0 < x) : restRootA x ≤ 1 ↔ 5 ≤ x := by
  have hq := restQ_gt x hx
  have hq2 := restQ_sq x hx
  unfold restRootA
  rw [div_le_one hx]
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith

theorem restRootB_sq_lt_one (x : ℝ) (hx : 0 < x) : restRootB x ^ 2 < 1 := by
  have hq := restQ_gt x hx
  have hq2 := restQ_sq x hx
  have hb : restRootB x * (restQ x + 2) = -1 := by
    unfold restRootB
    field_simp
    nlinarith
  have hb0 := (rest_weights x hx).2.1
  nlinarith

theorem rest_root_of_char (m : ℝ) (y : ℝ) (hy : y ≠ 0) (hc : (5 + m) * y ^ 2 = 4 * y + 1) :
    dispersion m 0 ((y + y⁻¹) / 2) = 0 := by
  rw [disp_eq, qa_k0, qb_k0, qc_k0]
  have key : 4 * y ^ 2 * ((-20 - 4 * m) * ((y + y⁻¹) / 2) ^ 2 + (-32 - 8 * m) * ((y + y⁻¹) / 2) + ((m + 6) ^ 2 + 16)) =
      4 * ((5 + m) - y ^ 2 - 4 * y) * ((5 + m) * y ^ 2 - 4 * y - 1) := by
    field_simp
    ring
  rw [hc] at key
  have h4 : 4 * y ^ 2 ≠ 0 := by positivity
  have hz : 4 * y ^ 2 * ((-20 - 4 * m) * ((y + y⁻¹) / 2) ^ 2 + (-32 - 8 * m) * ((y + y⁻¹) / 2) + ((m + 6) ^ 2 + 16)) =
      0 := by rw [key]; ring
  rcases mul_eq_zero.1 hz with h | h
  · exact absurd h h4
  · exact h

theorem rest_upper (m : ℝ) (hm : -3 < m) : (restRootA (5 + m) + (restRootA (5 + m))⁻¹) / 2 = upperRoot m 0 := by
  have hx : (0 : ℝ) < 5 + m := by linarith
  obtain ⟨ha, -, -, -⟩ := rest_weights (5 + m) hx
  have hr := rest_root_of_char m _ ha.ne' (rest_char_a (5 + m) hx)
  obtain ⟨hl, hu, hf⟩ := factors_explicit m hm 0
  rw [hf] at hr
  have hw : 1 ≤ (restRootA (5 + m) + (restRootA (5 + m))⁻¹) / 2 := by
    have : (restRootA (5 + m) - 1) ^ 2 / restRootA (5 + m) ≥ 0 := div_nonneg (sq_nonneg _) ha.le
    have e : (restRootA (5 + m) + (restRootA (5 + m))⁻¹) / 2 - 1 = (restRootA (5 + m) - 1) ^ 2 / restRootA (5 + m) / 2 := by
      field_simp
      ring
    linarith
  rcases mul_eq_zero.1 hr with h | h
  · rcases mul_eq_zero.1 h with h' | h'
    · exact absurd h' (qa_neg m hm 0).ne
    · exfalso
      linarith
  · linarith

theorem rest_lower (m : ℝ) (hm : -3 < m) : (restRootB (5 + m) + (restRootB (5 + m))⁻¹) / 2 = lowerRoot m 0 := by
  have hx : (0 : ℝ) < 5 + m := by linarith
  obtain ⟨-, hb, -, -⟩ := rest_weights (5 + m) hx
  have hb0 : restRootB (5 + m) ≠ 0 := hb.ne
  have hr := rest_root_of_char m _ hb.ne (rest_char_b (5 + m) hx)
  obtain ⟨hl, hu, hf⟩ := factors_explicit m hm 0
  rw [hf] at hr
  have hw : (restRootB (5 + m) + (restRootB (5 + m))⁻¹) / 2 ≤ -1 := by
    have e : (restRootB (5 + m) + (restRootB (5 + m))⁻¹) / 2 + 1 = (restRootB (5 + m) + 1) ^ 2 / restRootB (5 + m) / 2 := by
      field_simp
      ring
    have : (restRootB (5 + m) + 1) ^ 2 / restRootB (5 + m) ≤ 0 := div_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hb.le
    linarith
  rcases mul_eq_zero.1 hr with h | h
  · rcases mul_eq_zero.1 h with h' | h'
    · exact absurd h' (qa_neg m hm 0).ne
    · linarith
  · exfalso
    linarith

theorem rest_factor_of_tick (y : ℝ) (hy0 : y ≠ 0) (hy1 : |y| ≤ 1) :
    Real.exp (-(2 * rate ((y + y⁻¹) / 2))) = y ^ 2 := by
  have hay : 0 < |y| := abs_pos.2 hy0
  have hw : |(y + y⁻¹) / 2| = (|y| + |y|⁻¹) / 2 := by
    rcases lt_or_gt_of_ne hy0 with hneg | hpos
    · rw [abs_of_neg hneg, abs_of_neg (by
        have : y⁻¹ < 0 := inv_lt_zero.2 hneg
        linarith)]
      rw [show (-y + (-y)⁻¹) / 2 = -((y + y⁻¹) / 2) by rw [inv_neg]; ring]
    · rw [abs_of_pos hpos, abs_of_pos (by positivity)]
  have hsq : ((y + y⁻¹) / 2) ^ 2 - 1 = ((|y|⁻¹ - |y|) / 2) ^ 2 := by
    rw [show ((y + y⁻¹) / 2) ^ 2 = |(y + y⁻¹) / 2| ^ 2 from (sq_abs _).symm, hw]
    field_simp
    ring
  have hnn : 0 ≤ (|y|⁻¹ - |y|) / 2 := by
    have : 1 ≤ |y|⁻¹ := one_le_inv_iff₀.2 ⟨hay, hy1⟩
    linarith
  unfold rate
  rw [hw, hsq, Real.sqrt_sq hnn, show (|y| + |y|⁻¹) / 2 + (|y|⁻¹ - |y|) / 2 = |y|⁻¹ by ring,
    exp_neg_two_log _ (by positivity), inv_pow, inv_inv, sq_abs]

def restDoublerFactor (m : ℝ) (k : Fin 3 → ℝ) : ℝ := Real.exp (-(2 * rate (lowerRoot m k)))

theorem rest_factors_are_the_dispersions (m : ℝ) (hm : 0 ≤ m) :
    restRootA (5 + m) ^ 2 = waveFactor m 0 ∧ restRootB (5 + m) ^ 2 = restDoublerFactor m 0 ∧
      0 < restRootA (5 + m) ^ 2 ∧ restRootA (5 + m) ^ 2 ≤ 1 ∧ 0 < restRootB (5 + m) ^ 2 ∧ restRootB (5 + m) ^ 2 < 1 := by
  have hx : (0 : ℝ) < 5 + m := by linarith
  have hm3 : (-3 : ℝ) < m := by linarith
  obtain ⟨ha, hb, -, -⟩ := rest_weights (5 + m) hx
  have ha1 : restRootA (5 + m) ≤ 1 := (restRootA_le_one_iff _ hx).2 (by linarith)
  have hb1 := restRootB_sq_lt_one (5 + m) hx
  have hbabs : |restRootB (5 + m)| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith
  refine ⟨?_, ?_, pow_pos ha 2, by nlinarith, by nlinarith [mul_pos_of_neg_of_neg hb hb], hb1⟩
  · unfold waveFactor waveRate
    rw [← rest_upper m hm3, rest_factor_of_tick _ ha.ne' (by rw [abs_of_pos ha]; exact ha1)]
  · unfold restDoublerFactor
    rw [← rest_lower m hm3, rest_factor_of_tick _ hb.ne hbabs]

def restTwoTickSource (x : ℝ) : ℕ → ℝ := fun i => if i = 0 then -restRootB x else 1

theorem rest_growing_mode (m : ℝ) (hm0 : m < 0) (hm5 : -5 < m) :
    1 < restRootA (5 + m) ^ 2 ∧
      0 < ∑ i ∈ ({0, 1} : Finset ℕ), ∑ j ∈ ({0, 1} : Finset ℕ),
          restTwoTickSource (5 + m) i * restTwoTickSource (5 + m) j * restSeq (5 + m) (i + j) ∧
        ∑ i ∈ ({0, 1} : Finset ℕ), ∑ j ∈ ({0, 1} : Finset ℕ),
            restTwoTickSource (5 + m) i * restTwoTickSource (5 + m) j * restSeq (5 + m) (i + j) <
          ∑ i ∈ ({0, 1} : Finset ℕ), ∑ j ∈ ({0, 1} : Finset ℕ),
            restTwoTickSource (5 + m) i * restTwoTickSource (5 + m) j * restSeq (5 + m) (i + j + 2) := by
  have hx : (0 : ℝ) < 5 + m := by linarith
  obtain ⟨ha, hb, hA, hB⟩ := rest_weights (5 + m) hx
  have ha1 : 1 < restRootA (5 + m) := by
    by_contra h
    push_neg at h
    have := (restRootA_le_one_iff _ hx).1 h
    linarith
  have hga2 : 1 < restRootA (5 + m) ^ 2 := by nlinarith
  have s0 : restTwoTickSource (5 + m) 0 = -restRootB (5 + m) := by simp [restTwoTickSource]
  have s1 : restTwoTickSource (5 + m) 1 = 1 := by simp [restTwoTickSource]
  have hB0 : restModeB (5 + m) {0, 1} (restTwoTickSource (5 + m)) = 0 := by
    unfold restModeB
    rw [Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1), s0, s1]
    ring
  have hA0 : restModeA (5 + m) {0, 1} (restTwoTickSource (5 + m)) =
      Real.sqrt (restWeightA (5 + m)) * (restRootA (5 + m) - restRootB (5 + m)) := by
    unfold restModeA
    rw [Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1), s0, s1]
    ring
  have hpos : 0 < restModeA (5 + m) {0, 1} (restTwoTickSource (5 + m)) := by
    rw [hA0]
    exact mul_pos (Real.sqrt_pos.2 hA) (by linarith)
  refine ⟨hga2, ?_, ?_⟩
  · rw [rest_form_is_gram _ hx, hB0]
    nlinarith
  · rw [rest_form_is_gram _ hx, rest_transfer_is_diag _ hx, hB0]
    nlinarith [mul_pos hpos hpos]

theorem rest_contraction_iff (m : ℝ) (hm5 : -5 < m) :
    (∀ (S : Finset ℕ) (v : ℕ → ℝ), ∑ i ∈ S, ∑ j ∈ S, v i * v j * restSeq (5 + m) (i + j + 2) ≤
        ∑ i ∈ S, ∑ j ∈ S, v i * v j * restSeq (5 + m) (i + j)) ↔ 0 ≤ m := by
  have hx : (0 : ℝ) < 5 + m := by linarith
  constructor
  · intro h
    by_contra hm
    push_neg at hm
    obtain ⟨-, -, hlt⟩ := rest_growing_mode m hm hm5
    exact absurd (h {0, 1} (restTwoTickSource (5 + m))) (not_le.2 hlt)
  · intro hm S v
    obtain ⟨-, -, -, ha1, -, hb1⟩ := rest_factors_are_the_dispersions m hm
    rw [rest_form_is_gram _ hx, rest_transfer_is_diag _ hx]
    nlinarith [mul_self_nonneg (restModeA (5 + m) S v), mul_self_nonneg (restModeB (5 + m) S v)]

end

end RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum
