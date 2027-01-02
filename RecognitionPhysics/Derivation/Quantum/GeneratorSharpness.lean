import RecognitionPhysics.Derivation.Quantum.GeneratorTests

/-!
# Why the square root appears

Near the zero generator the missed probability is at most quadratic.
Along any nonzero traceless direction this rules out a uniform linear bound
on generator error in terms of the sum of the two losses, even with perfect
trace calibration and an arbitrarily small positive norm budget.
-/

namespace RecognitionPhysics.Derivation.Quantum.GeneratorRate

open Matrix UnitaryStep SharpCriterion Generator
open RecognitionPhysics.Consciousness.SharpDecisionRecovery
open RecognitionPhysics.Consciousness.KrausScalarGramRecovery
open scoped Matrix.Norms.L2Operator ComplexOrder

noncomputable section

variable {I A J : Type} [Fintype I] [DecidableEq I] [Fintype A]
  {K L : A → Matrix I I ℂ} {H G : Matrix I I ℂ} {W V : ℝ → Matrix I I ℂ}

open SharpRate BornBridge
open RecognitionPhysics.Consciousness.CalibratedDecisionRecovery
open RecognitionPhysics.Consciousness.FiniteDecisionRecovery
open RecognitionPhysics.Consciousness.FiniteRecoveryChannel

variable [Nonempty I]

omit [Nonempty I] in
theorem energy_upper (X : Matrix I I ℂ) : energy X ≤ Fintype.card I * ‖X‖ ^ 2 := by
  have e := (Complex.re_le_norm _).trans (trace_bound (Xᴴ * X))
  rw [Matrix.l2_opNorm_conjTranspose_mul_self,← sq] at e
  exact e

theorem commutator_bound (h : Interpolation K H W) (t : ℝ) (P : Matrix I I ℂ) :
    energy (P * W t - W t * P) ≤
      Fintype.card I * (2 * ‖P‖ * (‖H‖ * |t|)) ^ 2 := by
  have split : P * W t - W t * P = P * (W t - 1) - (W t - 1) * P := by
    rw [Matrix.mul_sub,Matrix.sub_mul,one_mul,mul_one]
    abel
  apply (energy_upper _).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  rw [split]
  apply (norm_sub_le _ _).trans
  apply (add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans
  rw [mul_comm ‖W t - 1‖,← two_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_left (path_speed h t) (by positivity)

variable [Fintype J] {S : J → Matrix I I ℂ}

/-- Total rank-independent upper weight of the family of tests. -/
def weight (S : J → Matrix I I ℂ) : ℝ :=
  ∑ j, 2 * (Fintype.card I : ℝ) * ‖positiveProjection (S j)‖ ^ 2

theorem weight_nonneg (S : J → Matrix I I ℂ) : 0 ≤ weight S :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem quadratic (hs : Sharp S) (hh : H.IsHermitian) (t : ℝ) :
    loss S t H 0 ≤ weight S * t ^ 2 * ‖H‖ ^ 2 := by
  have hz : (0 : Matrix I I ℂ).IsHermitian := by simp [Matrix.IsHermitian]
  have he := penalty_eq hh hz hs t
  rw [show path (0 : Matrix I I ℂ) t = 1 by simp [path],
    conjTranspose_one,one_mul] at he
  rw [← mul_le_mul_iff_right₀ (show (0:ℝ) < 2 by norm_num),← he,weight,penalty,
    Finset.sum_mul,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  apply (commutator_bound (path_step hh) t _).trans
  rw [mul_pow,mul_pow,mul_pow,sq_abs]
  apply le_of_eq
  ring

omit [Nonempty I] in
theorem direction {a b : I} (hab : a ≠ b) :
    ∃ H : Matrix I I ℂ, H.IsHermitian ∧ H.trace = 0 ∧ H ≠ 0 := by
  let H := single a a (1 : ℂ) - single b b (1 : ℂ)
  have hh : H.IsHermitian := by simp [H,Matrix.IsHermitian]
  have he : H.trace = 0 := by simp [H,Matrix.trace_sub]
  have hn : H ≠ 0 := by
    intro e
    have := congrArg (fun M => M a a) e
    simp [H,hab.symm] at this
  exact ⟨H,hh,he,hn⟩

omit [Nonempty I] in
theorem scale_direction (hh : H.IsHermitian) (ht : H.trace = 0)
    (hne : H ≠ 0) {r : ℝ} (hp : 0 < r) :
    ∃ X : Matrix I I ℂ, X.IsHermitian ∧ X.trace = 0 ∧ ‖X‖ = r := by
  have hn := norm_pos_iff.mpr hne
  let X := (r / ‖H‖) • H
  have hX : X.IsHermitian := by
    unfold X Matrix.IsHermitian
    rw [conjTranspose_smul,star_trivial,hh.eq]
  have hx : ‖X‖ = r := by
    unfold X
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < r / ‖H‖),
      div_mul_cancel₀ _ hn.ne']
  exact ⟨X,hX,by simp [X,trace_smul,ht],hx⟩

/-- At every positive tolerance the ambiguity reaches a fixed multiple
of the square root of that tolerance, up to the chosen norm budget. -/
theorem ambiguity (hs : Sharp S) {a b : I} (hab : a ≠ b) (θ : ℝ)
    {B δ : ℝ} (hb : 0 < B) (hd : 0 < δ) :
    ∃ X : Matrix I I ℂ, X.IsHermitian ∧ X.trace = 0 ∧
      ‖X‖ = min B (Real.sqrt (δ / (1 + weight S * (1 + θ ^ 2)))) ∧
      loss S 1 X 0 + loss S θ X 0 ≤ δ := by
  let e := weight S * (1 + θ ^ 2)
  have he : 0 ≤ e := mul_nonneg (weight_nonneg S) (by positivity)
  let r := min B (Real.sqrt (δ / (1 + e)))
  have hp : 0 < r := lt_min hb (by positivity)
  have hr : r ^ 2 ≤ δ / (1 + e) :=
    (Real.le_sqrt hp.le (by positivity)).mp (min_le_right _ _)
  obtain ⟨H,hh,ht,hne⟩ := direction hab
  obtain ⟨X,hX,htX,hx⟩ := scale_direction hh ht hne hp
  refine ⟨X,hX,htX,hx,?_⟩
  apply (add_le_add (quadratic hs hX 1) (quadratic hs hX θ)).trans
  rw [hx]
  calc
    _ = r ^ 2 * e := by unfold e; ring
    _ ≤ r ^ 2 * (1 + e) := by nlinarith [sq_nonneg r]
    _ ≤ δ := (le_div_iff₀ (by positivity : 0 < 1 + e)).mp hr

theorem no_linear_bound (hs : Sharp S) (hh : H.IsHermitian) (ht : H.trace = 0)
    (hne : H ≠ 0) (θ : ℝ) {B C : ℝ} (hb : 0 < B) (hc : 0 ≤ C) :
    ∃ X : Matrix I I ℂ, X.IsHermitian ∧ X.trace = 0 ∧ 0 < ‖X‖ ∧ ‖X‖ ≤ B ∧
      C * (loss S 1 X 0 + loss S θ X 0) < ‖X‖ := by
  let D := C * (weight S + weight S * θ ^ 2)
  have hd : 0 ≤ D := by
    have := weight_nonneg S
    unfold D
    positivity
  let r := min B (1 / (D + 1))
  have hp : 0 < r := lt_min hb (by positivity)
  have hr : r * (D + 1) ≤ 1 := (le_div_iff₀ (by positivity : 0 < D + 1)).mp (min_le_right _ _)
  have hD : D * r < 1 := by linarith
  obtain ⟨X,hX,htX,hx⟩ := scale_direction hh ht hne hp
  refine ⟨X,hX,htX,by rwa [hx],hx.le.trans (min_le_left _ _),?_⟩
  apply (mul_le_mul_of_nonneg_left (add_le_add (quadratic hs hX 1) (quadratic hs hX θ)) hc).trans_lt
  rw [hx]
  calc
    _ = (D * r) * r := by unfold D; ring
    _ < r := mul_lt_of_lt_one_left hp hD

/-- Any two different basis directions supply the required witness. -/
theorem two_entries (hs : Sharp S) {a b : I} (hab : a ≠ b) (θ : ℝ)
    {B C : ℝ} (hb : 0 < B) (hc : 0 ≤ C) :
    ∃ X : Matrix I I ℂ, X.IsHermitian ∧ X.trace = 0 ∧ 0 < ‖X‖ ∧ ‖X‖ ≤ B ∧
      C * (loss S 1 X 0 + loss S θ X 0) < ‖X‖ := by
  obtain ⟨H,hh,he,hn⟩ := direction hab
  exact no_linear_bound hs hh he hn θ hb hc

omit [Nonempty I] in
theorem loss_nonneg (hs : Sharp S) (hh : H.IsHermitian) (hg : G.IsHermitian) (t : ℝ) :
    0 ≤ loss S t H G := by
  have hp : 0 ≤ penalty S ((path G t)ᴴ * path H t) := Finset.sum_nonneg fun _ _ => energy_nonneg _
  rw [penalty_eq hh hg hs] at hp
  linarith

/-- The same notion of error used in the lower bound also controls the
distance from above when the family has a positive gap. -/
theorem upper (hs : Sharp S) (hh : H.IsHermitian) (hg : G.IsHermitian)
    (ht : H.trace = G.trace) {κ : ℝ} (hk : 0 < κ) (gap : Gap S κ)
    {t θ δ : ℝ} (m n : ℤ) (he : t = m + n * θ) (hp : 0 < t)
    (hsmall : 4 * (‖H‖ + ‖G‖) * t ≤ 1)
    (hd : loss S 1 H G + loss S θ H G ≤ δ) :
    ‖H - G‖ ≤ (4 * (|(m : ℝ)| + |(n : ℝ)|) / t) * Real.sqrt (2 * δ / κ) := by
  have bound := finite_bound hh hg hs hk gap m n he hp hsmall
  rw [ht,sub_self,norm_zero,mul_zero,zero_div,add_zero] at bound
  have mono (x : ℝ) (hx : x ≤ δ) :
      Real.sqrt (2 * x / κ) ≤ Real.sqrt (2 * δ / κ) := by
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith) hk.le)
  have ha := mono _ ((le_add_of_nonneg_right (loss_nonneg hs hh hg θ)).trans hd)
  have hb := mono _ ((le_add_of_nonneg_left (loss_nonneg hs hh hg 1)).trans hd)
  apply bound.trans
  rw [div_mul_eq_mul_div,mul_assoc (4:ℝ),add_mul]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left ha (abs_nonneg _))
    (mul_le_mul_of_nonneg_left hb (abs_nonneg _))) (by norm_num)) hp.le

/-- Times 1 and √2 work throughout the unit ball.
The short time 5√2 − 7 is in (0,1/8). -/
theorem unit_ball (hs : Sharp S) (hh : H.IsHermitian) (hg : G.IsHermitian)
    (hH : ‖H‖ ≤ 1) (hG : ‖G‖ ≤ 1) (ht : H.trace = G.trace)
    {κ δ : ℝ} (hk : 0 < κ) (gap : Gap S κ)
    (hd : loss S 1 H G + loss S (Real.sqrt 2) H G ≤ δ) :
    ‖H - G‖ ≤ 48 / (5 * Real.sqrt 2 - 7) * Real.sqrt (2 * δ / κ) := by
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hn := Real.sqrt_nonneg (2:ℝ)
  have hp : 0 < 5 * Real.sqrt 2 - 7 := by nlinarith
  have hlo : 8 * (5 * Real.sqrt 2 - 7) < 1 := by nlinarith
  have he : 5 * Real.sqrt 2 - 7 = ((-7 : ℤ) : ℝ) + (5 : ℤ) * Real.sqrt 2 := by
    norm_num
    ring
  have hsmall : 4 * (‖H‖ + ‖G‖) * (5 * Real.sqrt 2 - 7) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (by linarith : 4 * (‖H‖ + ‖G‖) ≤ 8) hp.le).trans hlo.le
  have e := upper hs hh hg ht hk gap (-7) 5 he hp hsmall hd
  norm_num at e
  exact e

end

end RecognitionPhysics.Derivation.Quantum.GeneratorRate
