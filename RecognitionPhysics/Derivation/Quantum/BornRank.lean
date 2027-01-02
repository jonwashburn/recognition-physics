import RecognitionPhysics.Derivation.Foundation.BornLawFromThePass

/-!
# The exact real dimension condition for orthogonal splitting

The law applies to all real-orthogonal parts in the unit ball.
A vector and its negative have the same orthogonal completion to the
unit sphere. Equal-length vectors are the sum and the difference of
two orthogonal parts. These two facts already give radiality in a plane.
-/

namespace RecognitionPhysics.Derivation.Quantum.PassThreshold

open Foundation.BornLawFromThePass

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem unit_rescale {x : E} (hx : x ≠ 0) : ‖‖x‖⁻¹ • x‖ = 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

/-- Only one orthogonal direction is needed. -/
theorem perpendicular (hd : Module.finrank ℝ E ≠ 1) {x : E} (hx : x ≠ 0) :
    ∃ y : E, ‖y‖ = 1 ∧ inner ℝ x y = 0 := by
  have out := mt (finrank_eq_one_iff_of_nonzero' x hx).mpr hd
  push Not at out
  obtain ⟨v,hv⟩ := out
  let a := inner ℝ x v / inner ℝ x x
  let w := v - a • x
  have hw : w ≠ 0 := sub_ne_zero.mpr (hv a).symm
  have how : inner ℝ x w = 0 := by
    rw [show w = v - a • x from rfl,inner_sub_right,real_inner_smul_right,
      show a = inner ℝ x v / inner ℝ x x from rfl,div_mul_cancel₀ _ (inner_self_ne_zero.mpr hx),sub_self]
  exact ⟨‖w‖⁻¹ • w,unit_rescale hw,by rw [real_inner_smul_right,how,mul_zero]⟩

theorem even_count (L : PassLaw E) (hd : Module.finrank ℝ E ≠ 1)
    (x : E) (hx : ‖x‖ ≤ 1) : L.count (-x) = L.count x := by
  by_cases hz : x = 0
  · simp [hz]
  obtain ⟨y,hy,ho⟩ := perpendicular hd hz
  let z := Real.sqrt (1 - ‖x‖ ^ 2) • y
  have hlen : ‖z‖ ^ 2 = 1 - ‖x‖ ^ 2 := by
    simp only [z,norm_smul,hy,mul_one,Real.norm_eq_abs,sq_abs]
    exact Real.sq_sqrt (by nlinarith [norm_nonneg x])
  have h1 : inner ℝ x z = 0 := by simp [z,real_inner_smul_right,ho]
  have h2 : inner ℝ (-x) z = 0 := by rw [inner_neg_left,h1,neg_zero]
  have hu (w : E) (he : ‖w‖ = ‖x‖) (h : inner ℝ w z = 0) : ‖w + z‖ = 1 := by
    have hs : ‖w + z‖ ^ 2 = 1 := by
      rw [norm_add_sq_real,h,he,hlen]
      ring
    nlinarith [norm_nonneg (w + z)]
  have hp := hu x rfl h1
  have hm := hu (-x) (norm_neg x) h2
  exact add_right_cancel ((L.split (-x) z h2 hm.le).symm.trans
    ((L.unit _ hm).trans ((L.unit _ hp).symm.trans (L.split x z h1 hp.le))))

theorem radial (L : PassLaw E) (hd : Module.finrank ℝ E ≠ 1)
    (x y : E) (hxy : ‖x‖ = ‖y‖) (hx : ‖x‖ ≤ 1) : L.count x = L.count y := by
  let a := (1 / 2 : ℝ) • (x + y)
  let b := (1 / 2 : ℝ) • (x - y)
  have hab : inner ℝ a b = 0 := by
    simp only [a,b,real_inner_smul_left,real_inner_smul_right,inner_sub_right,
      inner_add_left,real_inner_self_eq_norm_sq,real_inner_comm x y,hxy]
    ring
  have hp : a + b = x := by unfold a b; module
  have hm : a + -b = y := by unfold a b; module
  have hb : ‖b‖ ≤ 1 := by
    have hs := norm_add_sq_real a b
    rw [hp,hab] at hs
    nlinarith [sq_nonneg ‖a‖,norm_nonneg x]
  have h1 := L.split a b hab (by rw [hp]; exact hx)
  have h2 := L.split a (-b) (by rw [inner_neg_right,hab,neg_zero])
    (by rw [hm,← hxy]; exact hx)
  rw [hp] at h1
  rw [hm,even_count L hd b hb] at h2
  exact h1.trans h2.symm

/-- No continuity, finite-dimensionality or third real direction is required. -/
theorem square (L : PassLaw E) (hd : Module.finrank ℝ E ≠ 1)
    (x : E) (hx : ‖x‖ ≤ 1) : L.count x = ‖x‖ ^ 2 := by
  by_cases hz : x = 0
  · simp [hz,L.count_zero]
  let e := ‖x‖⁻¹ • x
  have he : ‖e‖ = 1 := unit_rescale hz
  obtain ⟨f,hf,ho⟩ := perpendicular hd (show e ≠ 0 from norm_ne_zero_iff.mp (by simp [he]))
  let g : ℝ → ℝ := fun t => L.count (Real.sqrt t • e)
  have len {v : E} (hv : ‖v‖ = 1) (t : ℝ) : ‖Real.sqrt t • v‖ = Real.sqrt t := by
    rw [norm_smul,hv,mul_one,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  have at_len (z : E) {t : ℝ} (ht : t ≤ 1) (hz : ‖z‖ = Real.sqrt t) :
      L.count z = g t := by
    apply radial L hd
    · rw [hz,len he]
    · rw [hz]
      exact (Real.sqrt_le_sqrt ht).trans_eq Real.sqrt_one
  have ha : CountsAdd g := by
    intro s t hs ht hst
    let a := Real.sqrt s • e
    let b := Real.sqrt t • f
    have hab : inner ℝ a b = 0 := by
      simp [a,b,real_inner_smul_left,real_inner_smul_right,ho]
    have hlen : ‖a + b‖ = Real.sqrt (s+t) := by
      have hs' : ‖a + b‖ ^ 2 = s + t := by
        rw [norm_add_sq_real,hab,show ‖a‖ = _ from len he s,show ‖b‖ = _ from len hf t,
          Real.sq_sqrt hs,Real.sq_sqrt ht]
        ring
      rw [← hs',Real.sqrt_sq (norm_nonneg _)]
    have hle : ‖a + b‖ ≤ 1 := by
      rw [hlen]
      exact (Real.sqrt_le_sqrt hst).trans_eq Real.sqrt_one
    exact (at_len _ hst hlen).symm.trans ((L.split a b hab hle).trans
      (congrArg (L.count a + ·) (at_len b (by linarith : t ≤ 1) (len hf t))))
  have hu : g 1 = 1 := L.unit _ (by rw [len he,Real.sqrt_one])
  have hb : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
  rw [at_len x hb (Real.sqrt_sq (norm_nonneg x)).symm,
    counts_linear ha (fun _ _ _ => L.nonneg _) (sq_nonneg _) hb,hu,mul_one]

end
end RecognitionPhysics.Derivation.Quantum.PassThreshold
