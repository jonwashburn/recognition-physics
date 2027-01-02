import RecognitionPhysics.Derivation.Quantum.Generator
import RecognitionPhysics.Derivation.Quantum.SharpRate
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Recovering the generator from two approximate observations

A step and its inverse have the same error up to a phase. Addition of
times adds error bounds. At a short positive integer combination of the two
times, compare W(t)V(−t) with its tangent at zero. Its derivative at s is
W(s) i(H − G) V(−s), so the remainder is bounded by a multiple of the very
difference we want to estimate. A trace observation removes the scalar term.
-/

namespace RecognitionPhysics.Derivation.Quantum.GeneratorRate

open Matrix UnitaryStep SharpCriterion Generator
open RecognitionPhysics.Consciousness.SharpDecisionRecovery
open RecognitionPhysics.Consciousness.KrausScalarGramRecovery
open scoped Matrix.Norms.L2Operator ComplexOrder

noncomputable section

variable {I A J : Type} [Fintype I] [DecidableEq I] [Fintype A]
  {K L : A → Matrix I I ℂ} {H G : Matrix I I ℂ} {W V : ℝ → Matrix I I ℂ}

variable [Nonempty I]

theorem unit_norm (h : Interpolation K H W) (s : ℝ) : ‖W s‖ = 1 :=
  CStarRing.norm_of_mem_unitary (Matrix.mem_unitaryGroup_iff'.mpr (h.2.2.2.2.2.1 s))

theorem path_speed (h : Interpolation K H W) (s : ℝ) : ‖W s - 1‖ ≤ ‖H‖ * |s| := by
  have hd (x : ℝ) (_ : x ∈ Set.univ) :
      HasDerivWithinAt W (W x * (Complex.I • H)) Set.univ x :=
    (h.2.2.2.2.2.2.2 x).hasDerivWithinAt
  have hb (x : ℝ) (_ : x ∈ Set.univ) : ‖W x * (Complex.I • H)‖ ≤ ‖H‖ := by
    apply (norm_mul_le _ _).trans
    rw [unit_norm h,norm_smul,Complex.norm_I,one_mul,one_mul]
  simpa only [h.2.2.2.1,sub_zero,Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
      (convex_univ (𝕜 := ℝ)) (Set.mem_univ 0) (Set.mem_univ s)

omit [Nonempty I] in
theorem relative_deriv (h : Interpolation K H W) (k : Interpolation L G V) (s : ℝ) :
    HasDerivAt (fun t => W t * V (-t)) (W s * (Complex.I • (H - G)) * V (-s)) s := by
  have hd := (h.2.2.2.2.2.2.2 s).mul ((k.2.2.2.2.2.2.2 (0 - s)).comp_const_sub 0 s)
  have hc : Commute (V (-s)) (Complex.I • G) := by
    rw [k.2.2.1]
    exact ((Commute.refl (Complex.I • G)).smul_left (-s)).exp_left ℝ
  simpa only [zero_sub,mul_neg,← sub_eq_add_neg,smul_sub,Matrix.mul_sub,Matrix.sub_mul,
    hc.eq,← Matrix.mul_assoc] using hd

theorem relative_slope (h : Interpolation K H W) (k : Interpolation L G V)
    (s : ℝ) (Y : Matrix I I ℂ) :
    ‖W s * Y * V (-s) - Y‖ ≤ (‖H‖ + ‖G‖) * |s| * ‖Y‖ := by
  have split : W s * Y * V (-s) - Y =
      (W s - 1) * Y * V (-s) + Y * (V (-s) - 1) := by
    rw [Matrix.sub_mul,one_mul,Matrix.sub_mul,Matrix.mul_sub,mul_one]
    abel
  rw [split]
  refine (norm_add_le _ _).trans ?_
  have first : ‖(W s - 1) * Y * V (-s)‖ ≤ (‖H‖ * |s|) * ‖Y‖ := by
    apply (norm_mul_le _ _).trans
    rw [unit_norm k,mul_one]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (path_speed h s) (norm_nonneg _))
  have last : ‖Y * (V (-s) - 1)‖ ≤ ‖Y‖ * (‖G‖ * |s|) := by
    apply (norm_mul_le _ _).trans
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    simpa only [abs_neg] using path_speed k (-s)
  exact (add_le_add first last).trans (by apply le_of_eq; ring)

theorem relative_bound (h : Interpolation K H W) (k : Interpolation L G V)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖W t * V (-t) - 1 - t • (Complex.I • (H - G))‖ ≤
      (‖H‖ + ‖G‖) * t * ‖H - G‖ * t := by
  let Y := Complex.I • (H - G)
  let F (x : ℝ) := W x * V (-x) - 1 - x • Y
  have hd (x : ℝ) (_ : x ∈ Set.Icc 0 t) :
      HasDerivWithinAt F (W x * Y * V (-x) - Y) (Set.Icc 0 t) x := by
    have e := ((relative_deriv h k x).sub_const 1).sub ((hasDerivAt_id' x).smul_const Y)
    simpa only [one_smul] using e.hasDerivWithinAt (s := Set.Icc 0 t)
  have hb (x : ℝ) (hx : x ∈ Set.Ico 0 t) :
      ‖W x * Y * V (-x) - Y‖ ≤ (‖H‖ + ‖G‖) * t * ‖H - G‖ := by
    apply (relative_slope h k x Y).trans
    rw [abs_of_nonneg hx.1,show ‖Y‖ = ‖H - G‖ by unfold Y; rw [norm_smul,
      Complex.norm_I,one_mul]]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx.2.le
      (by positivity)) (norm_nonneg _)
  have eq : F 0 = 0 := by simp [F,h.2.2.2.1,k.2.2.2.1]
  simpa only [eq,sub_zero] using
    norm_image_sub_le_of_norm_deriv_le_segment' hd hb t (Set.right_mem_Icc.mpr ht)

omit [Nonempty I] in
theorem trace_bound (X : Matrix I I ℂ) : ‖X.trace‖ ≤ (Fintype.card I : ℝ) * ‖X‖ := by
  have he (i : I) : ‖X i i‖ ≤ ‖X‖ := by
    let x := EuclideanSpace.single i (1 : ℂ)
    let y := (EuclideanSpace.equiv I ℂ).symm (X *ᵥ x)
    have e : ‖y i‖ ≤ ‖X‖ * ‖x‖ :=
      (PiLp.norm_apply_le y i).trans (Matrix.l2_opNorm_mulVec X x)
    simpa [y,x,Matrix.mulVec, dotProduct,EuclideanSpace.single_apply] using e
  change ‖∑ i, X i i‖ ≤ _
  apply (norm_sum_le _ _).trans
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    (Finset.sum_le_sum (s := Finset.univ) (fun i _ => he i))

theorem undo_scalar (X : Matrix I I ℂ) (z : ℂ) :
    ‖X‖ ≤ 2 * ‖X - z • (1 : Matrix I I ℂ)‖ + ‖X.trace‖ / Fintype.card I := by
  have hn : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  have e := trace_bound (X - z • (1 : Matrix I I ℂ))
  rw [Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_one,smul_eq_mul,
    norm_sub_rev] at e
  have sub := (norm_sub_norm_le (z * (Fintype.card I : ℂ)) X.trace).trans e
  rw [norm_mul,Complex.norm_natCast] at sub
  have hz : ‖z‖ - ‖X - z • (1 : Matrix I I ℂ)‖ ≤ ‖X.trace‖ / Fintype.card I := by
    rw [le_div_iff₀ hn]
    linarith
  have triangle := norm_sub_norm_le X (z • (1 : Matrix I I ℂ))
  rw [norm_smul,norm_one,mul_one] at triangle
  linarith

/-- Closeness up to a common complex multiplier of modulus at most one. -/
def Near (W V : ℝ → Matrix I I ℂ) (t ε : ℝ) : Prop :=
  ∃ c : ℂ, ‖c‖ ≤ 1 ∧ ‖W t - c • V t‖ ≤ ε

theorem local_bound (h : Interpolation K H W) (k : Interpolation L G V)
    {t ε : ℝ} (ht : 0 < t) (hs : 4 * (‖H‖ + ‖G‖) * t ≤ 1)
    (he : Near W V t ε) :
    ‖H - G‖ ≤ 4 * ε / t + 2 * ‖H.trace - G.trace‖ / Fintype.card I := by
  obtain ⟨c,_,hc⟩ := he
  let X := t • (Complex.I • (H - G))
  let R := W t * V (-t)
  have hR : ‖R - c • (1 : Matrix I I ℂ)‖ ≤ ε := by
    have e := norm_mul_le (W t - c • V t) (V (-t))
    rw [unit_norm k,mul_one,Matrix.sub_mul,Matrix.smul_mul,← k.2.2.2.2.1 t,
      add_neg_cancel,k.2.2.2.1] at e
    exact e.trans hc
  have hX : ‖X - (c - 1) • (1 : Matrix I I ℂ)‖ ≤
      (‖H‖ + ‖G‖) * t * ‖H - G‖ * t + ε := by
    rw [sub_smul,one_smul]
    have e : X - (c • (1 : Matrix I I ℂ) - 1) =
        -(R - 1 - X) + (R - c • (1 : Matrix I I ℂ)) := by abel
    rw [e]
    apply (norm_add_le _ _).trans
    rw [norm_neg]
    exact add_le_add (relative_bound h k ht.le) hR
  have e := undo_scalar X (c - 1)
  replace e := e.trans (add_le_add_left (mul_le_mul_of_nonneg_left hX (by norm_num : (0:ℝ) ≤ 2)) _)
  have nx : ‖X‖ = t * ‖H - G‖ := by
    simp [X,norm_smul,Real.norm_eq_abs,abs_of_pos ht]
  have tx : ‖X.trace‖ = t * ‖H.trace - G.trace‖ := by
    simp [X,Matrix.trace_smul,Matrix.trace_sub,Real.norm_eq_abs,abs_of_pos ht]
  rw [nx,tx,mul_div_assoc] at e
  apply le_of_mul_le_mul_left _ ht
  rw [mul_add,mul_div_cancel₀ _ ht.ne',mul_div_assoc (2:ℝ)]
  linarith [mul_le_mul_of_nonneg_right hs (show 0 ≤ t * ‖H - G‖ by positivity)]

variable {s t ε η : ℝ}

theorem Near.add (a : Near W V s ε) (b : Near W V t η)
    (h : Interpolation K H W) (k : Interpolation L G V) :
    Near W V (s + t) (ε + η) := by
  obtain ⟨c,hc,ac⟩ := a
  obtain ⟨d,hd,bd⟩ := b
  refine ⟨c*d,by rw [norm_mul]; exact mul_le_one₀ hc (norm_nonneg _) hd,?_⟩
  have e : W (s+t) - (c*d) • V (s+t) =
      (W s - c • V s) * W t + (c • V s) * (W t - d • V t) := by
    rw [h.2.2.2.2.1,k.2.2.2.2.1,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_smul,
      Matrix.smul_mul,Matrix.smul_mul,smul_smul,mul_comm d]
    abel
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · apply (norm_mul_le _ _).trans
    rwa [unit_norm h,mul_one]
  · apply (norm_mul_le _ _).trans
    rw [norm_smul,unit_norm k,mul_one]
    exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans bd

omit [Nonempty I] in
theorem Near.neg (a : Near W V t ε) (h : Interpolation K H W) (k : Interpolation L G V) :
    Near W V (-t) ε := by
  obtain ⟨c,hc,ac⟩ := a
  refine ⟨star c,by rwa [norm_star],?_⟩
  rw [inverse_time h,inverse_time k,← Matrix.conjTranspose_smul,
    ← Matrix.conjTranspose_sub,Matrix.l2_opNorm_conjTranspose]
  exact ac

theorem Near.multiple (a : Near W V t ε) (h : Interpolation K H W) (k : Interpolation L G V)
    (n : ℤ) : Near W V (n * t) (|(n : ℝ)| * ε) := by
  have nat (m : ℕ) : Near W V (m * t) (m * ε) := by
    induction m with
    | zero =>
      exact ⟨1,by simp,by simp [h.2.2.2.1,k.2.2.2.1]⟩
    | succ m ih =>
      simpa only [Nat.cast_succ,add_mul,one_mul] using ih.add a h k
  cases n with
  | ofNat m => simpa using nat m
  | negSucc m =>
      have hn : ((Int.negSucc m : ℤ) : ℝ) = -((m+1 : ℕ) : ℝ) := by simp [Int.cast_negSucc]
      rw [hn,abs_neg,abs_of_nonneg (Nat.cast_nonneg _),neg_mul]
      exact (nat (m+1)).neg h k

/-- An integer combination of the sample times gives a positive short time.
The coefficients enter the bound explicitly. -/
theorem two_samples (h : Interpolation K H W) (k : Interpolation L G V)
    {θ : ℝ} (a : Near W V 1 ε) (b : Near W V θ η)
    (m n : ℤ) (ht : t = m + n * θ) (hpos : 0 < t) (hs : 4 * (‖H‖ + ‖G‖) * t ≤ 1) :
    ‖H - G‖ ≤ 4 * (|(m : ℝ)| * ε + |(n : ℝ)| * η) / t +
      2 * ‖H.trace - G.trace‖ / Fintype.card I := by
  apply local_bound h k hpos hs
  rw [ht]
  simpa only [mul_one] using (a.multiple h k m).add (b.multiple h k n) h k

/-- Once the norm budget is given, one choice works for all generators in it. -/
theorem short_time {θ : ℝ} (hi : Irrational θ) (B : ℝ) :
    ∃ m n : ℤ, ∃ t : ℝ, t = m + n * θ ∧ 0 < t ∧ 4 * B * t ≤ 1 := by
  have hd : Dense (AddSubgroup.closure {θ, (1 : ℝ)} : Set ℝ) :=
    dense_addSubgroupClosure_pair_iff.mpr (by simpa using hi)
  have hp : 0 < 4 * |B| + 1 := by positivity
  obtain ⟨t,hm,ht⟩ := hd.exists_between (one_div_pos.mpr hp)
  obtain ⟨n,m,e⟩ := AddSubgroup.mem_closure_pair.mp hm
  rw [zsmul_eq_mul,zsmul_eq_mul,mul_one,add_comm] at e
  refine ⟨m,n,t,e.symm,ht.1,?_⟩
  have g := (lt_div_iff₀ hp).mp ht.2
  linarith [ht.1,mul_le_mul_of_nonneg_right (le_abs_self B) ht.1.le]

end

end RecognitionPhysics.Derivation.Quantum.GeneratorRate
