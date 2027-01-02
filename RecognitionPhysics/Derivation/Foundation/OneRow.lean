import RecognitionPhysics.Derivation.Foundation.MidpointCosts

/-!
# A single comparison row

It suffices to compare against a ratio that costs one, with midpoint
preservation across that whole row and a separate value at (1,1).
The recurrence at this step gives centered identities at its integer
multiples. Convexity in the ratio and curvature at the origin then
bound every left secant at those points. The ratio of the shifted cost
to the argument has a positive limit, which fixes the cost everywhere.
-/

namespace RecognitionPhysics.Derivation.Foundation.AttainedCosts

open LedgerCanonicality DAlembert.LedgerFactorization Filter Topology Set

noncomputable section

private theorem increasing_right {f : ℝ → ℝ} {r : ℝ} (hf : HasDerivAt f r 0)
    (hp : 0 < r) (hz : f 0 = 0) : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < f t := by
  filter_upwards [hf.tendsto_slope_zero_right.eventually (Ioi_mem_nhds hp),
    self_mem_nhdsWithin] with t h ht
  simp only [zero_add, hz, sub_zero, smul_eq_mul] at h
  exact pos_of_mul_pos_right h (inv_pos.mpr (show 0 < t from ht)).le

/-- Unit curvature excludes a larger multiple of the hyperbolic cosine
difference as a global lower bound. No extra smoothness is assumed. -/
theorem curvature_bound (A : AdmissibleCost) {c : ℝ}
    (h : ∀ t, c * (Real.cosh t - 1) ≤ A.J (Real.exp t)) : c ≤ 1 := by
  by_contra! hc
  let f : ℝ → ℝ := fun t => A.J (Real.exp t)
  have hf : Continuous f :=
    A.continuous.comp_continuous Real.continuous_exp (fun x => Real.exp_pos x)
  have h0 : deriv f 0 = 0 := by
    have hsym : (fun t => f (-t)) = f := by
      funext t
      unfold f
      rw [Real.exp_neg, ← A.reciprocal_sym _ (Real.exp_pos t)]
    have d := deriv_comp_neg f 0
    rw [hsym, neg_zero] at d
    linarith
  have hd : HasDerivAt (deriv f) 1 0 := by
    have e : deriv (deriv f) 0 = 1 := A.calibration
    have d := (differentiableAt_of_deriv_ne_zero (e.trans_ne one_ne_zero)).hasDerivAt
    rwa [e] at d
  let g := fun t => c * (Real.cosh t - 1) - f t
  have hm : HasDerivAt (fun t => c * Real.sinh t - deriv f t) (c - 1) 0 := by
    simpa using ((Real.hasDerivAt_sinh 0).const_mul c).sub hd
  have hnear : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < deriv g t := by
    filter_upwards [increasing_right hd one_pos h0,
      increasing_right hm (sub_pos.mpr hc) (by simp [h0])] with t ht hp
    have d := (differentiableAt_of_deriv_ne_zero ht.ne').hasDerivAt
    have e : HasDerivAt g (c * Real.sinh t - deriv f t) t :=
      (((Real.hasDerivAt_cosh t).sub_const 1).const_mul c).sub d
    rwa [e.deriv]
  obtain ⟨δ,hδ,hit⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hnear
  have grow : StrictMonoOn g (Icc 0 δ) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 δ)
    · exact ((continuous_const.mul (Real.continuous_cosh.sub continuous_const)).sub hf).continuousOn
    · rw [interior_Icc]
      exact fun _ ht => hit ht
  have hlt := grow (left_mem_Icc.mpr (le_of_lt hδ)) (right_mem_Icc.mpr (le_of_lt hδ)) hδ
  simp only [g, f, Real.cosh_zero, Real.exp_zero, A.unit_norm] at hlt
  linarith [h δ]

/-- The shifted cost at a ratio, per unit of that ratio. -/
def perUnit (A : AdmissibleCost) (x : ℝ) := (A.J x + 1) / x

/-- The comparison identity centered at one specified positive ratio. -/
def CenteredAt (A : AdmissibleCost) (x : ℝ) : Prop :=
  ∀ t : ℝ, A.J (x * Real.exp t) + A.J (x * Real.exp (-t)) + 2 =
    2 * (A.J x + 1) * (A.J (Real.exp t) + 1)

theorem CenteredAt.left_bound {A : AdmissibleCost} {x : ℝ}
    (h : CenteredAt A x) {y : ℝ} (hy : 0 < y) (lt : y < x) :
    perUnit A x ≤ perUnit A y := by
  have hx := hy.trans lt
  have hf : 0 < A.J x + 1 := by linarith [nonneg A hx]
  have hxy := sub_pos.mpr lt
  have hs : (A.J x - A.J y) * x / ((x - y) * (A.J x + 1)) ≤ 1 := by
    apply curvature_bound A
    intro t
    let m := x * Real.cosh t
    have le : x ≤ m := by
      simpa [m] using mul_le_mul_of_nonneg_left (Real.one_le_cosh t) hx.le
    have hm : 0 < m := hx.trans_le le
    have he : A.J m + 1 ≤ (A.J x + 1) * (A.J (Real.exp t) + 1) := by
      have k := A.strict_convex.convexOn.2
        (show x * Real.exp t ∈ Ioi 0 from mul_pos hx (Real.exp_pos t))
        (show x * Real.exp (-t) ∈ Ioi 0 from mul_pos hx (Real.exp_pos (-t)))
        (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
      have hm' : 1/2 * (x * Real.exp t) + 1/2 * (x * Real.exp (-t)) = m := by
        unfold m
        rw [Real.cosh_eq]
        ring
      simp only [smul_eq_mul, hm'] at k
      linarith [h t]
    have hsec := A.strict_convex.convexOn.secant_mono (mem_Ioi.mpr hy)
      (mem_Ioi.mpr hx) (mem_Ioi.mpr hm) lt.ne' (lt.trans_le le).ne' le
    have ht := (div_le_div_iff₀ hxy (sub_pos.mpr (lt.trans_le le))).mp hsec
    rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos hxy hf)]
    have hh := mul_le_mul_of_nonneg_right he hxy.le
    unfold m at ht hh
    linarith
  rw [div_le_iff₀ (mul_pos hxy hf)] at hs
  unfold perUnit
  rw [div_le_div_iff₀ hx hy]
  linarith

/-- If centers occur arbitrarily high, the shifted cost per unit decreases. -/
theorem perUnit_anti (A : AdmissibleCost)
    (hc : ∀ x : ℝ, ∃ z, x < z ∧ CenteredAt A z) :
    Antitone (fun u => perUnit A (Real.exp u)) := by
  intro u v huv
  rcases huv.eq_or_lt with rfl | hl
  · exact le_rfl
  let x := Real.exp v
  let y := Real.exp u
  have hxy : y < x := Real.exp_lt_exp.mpr hl
  have hx : 0 < x := Real.exp_pos _
  have hy : 0 < y := Real.exp_pos _
  obtain ⟨z,hz,cz⟩ := hc x
  have hzy := hxy.trans hz
  have hp := hx.trans hz
  have hs := cz.left_bound hy hzy
  rw [perUnit, perUnit, div_le_div_iff₀ hp hy] at hs
  have hslope := A.strict_convex.convexOn.secant_mono (mem_Ioi.mpr hy)
    (mem_Ioi.mpr hx) (mem_Ioi.mpr hp) hxy.ne' hzy.ne' hz.le
  have hh := (div_le_div_iff₀ (sub_pos.mpr hxy) (sub_pos.mpr hzy)).mp hslope
  change perUnit A x ≤ perUnit A y
  rw [perUnit, perUnit, div_le_div_iff₀ hx hy]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hzy)
  linarith [mul_le_mul_of_nonneg_left hh hy.le, mul_le_mul_of_nonneg_left hs (sub_pos.mpr hxy).le]

theorem perUnit_lower (A : AdmissibleCost) {x : ℝ} (hx : 0 < x) :
    min (1/2) (A.J 2 / 2) ≤ perUnit A x := by
  unfold perUnit
  rw [le_div_iff₀ hx]
  rcases le_total x 2 with le | ge
  · have h := mul_le_mul_of_nonneg_right (min_le_left ((1:ℝ)/2) (A.J 2 / 2)) hx.le
    linarith [nonneg A hx]
  have h2 : 0 < A.J 2 := strict_above A (by norm_num) (by norm_num)
  have hsec := A.strict_convex.convexOn.secant_mono (mem_Ioi.mpr one_pos)
    (mem_Ioi.mpr (show (0:ℝ) < 2 by norm_num)) (mem_Ioi.mpr hx)
    (by norm_num) (by linarith) ge
  rw [A.unit_norm] at hsec
  have he := (div_le_div_iff₀ (by norm_num : (0:ℝ) < 2 - 1)
    (show 0 < x - 1 by linarith)).mp hsec
  have h := mul_le_mul_of_nonneg_right (min_le_right ((1:ℝ)/2) (A.J 2 / 2)) hx.le
  nlinarith

theorem perUnit_limit (A : AdmissibleCost)
    (hc : ∀ x : ℝ, ∃ z, x < z ∧ CenteredAt A z) :
    ∃ L : ℝ, 0 < L ∧ Tendsto (fun u => perUnit A (Real.exp u)) atTop (𝓝 L) := by
  let k := fun u => perUnit A (Real.exp u)
  have h (u : ℝ) : min (1/2) (A.J 2 / 2) ≤ k u := perUnit_lower A (Real.exp_pos u)
  have hb : BddBelow (range k) := ⟨_, forall_mem_range.mpr h⟩
  refine ⟨⨅ u, k u, ?_, tendsto_atTop_ciInf (perUnit_anti A hc) hb⟩
  have h2 : 0 < A.J 2 := strict_above A (by norm_num) (by norm_num)
  exact lt_of_lt_of_le (lt_min (by norm_num) (by positivity)) (le_ciInf h)

/-- At arbitrarily large centers the same positive limit occurs on all
three terms after dividing by the center. This determines the cost
at every fixed displacement. -/
theorem cofinal_canonical (A : AdmissibleCost)
    (hc : ∀ x : ℝ, ∃ z, x < z ∧ CenteredAt A z) :
    ∀ x : ℝ, 0 < x → A.J x = Cost.Jcost x := by
  obtain ⟨L,hL,hl⟩ := perUnit_limit A hc
  have he (u : ℝ) : ∃ w, u < w ∧ CenteredAt A (Real.exp w) := by
    obtain ⟨z,hz,ce⟩ := hc (Real.exp u)
    have hp : 0 < z := (Real.exp_pos _).trans hz
    refine ⟨Real.log z,(Real.lt_log_iff_exp_lt hp).mpr hz,?_⟩
    rwa [Real.exp_log hp]
  choose w hw cw using he
  have ht (t : ℝ) : Tendsto (fun u => w u + t) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (b - t)] with u hu
    linarith [hw u]
  have hw' : Tendsto w atTop atTop := by simpa using ht 0
  have hc' (t : ℝ) : Real.cosh t = A.J (Real.exp t) + 1 := by
    have h (u : ℝ) :
        perUnit A (Real.exp (w u + t)) * Real.exp t +
          perUnit A (Real.exp (w u + -t)) * Real.exp (-t) =
        2 * (A.J (Real.exp t) + 1) * perUnit A (Real.exp (w u)) := by
      unfold perUnit
      rw [Real.exp_add, Real.exp_add]
      field_simp
      linarith [cw u t]
    have eq := tendsto_nhds_unique
      (((hl.comp (ht t)).mul_const (Real.exp t)).add
        ((hl.comp (ht (-t))).mul_const (Real.exp (-t))) |>.congr' (Eventually.of_forall h))
      ((hl.comp hw').const_mul (2 * (A.J (Real.exp t) + 1)))
    apply mul_left_cancel₀ hL.ne'
    rw [Real.cosh_eq]
    linarith
  intro x hx
  have h := hc' (Real.log x)
  have hj := Cost.Jcost_exp_cosh (Real.log x)
  rw [Real.exp_log hx] at h hj
  linarith

/-- A single fixed comparison against all displacements propagates
to its whole geometric progression, which is unbounded. -/
theorem one_center (A : AdmissibleCost) {a : ℝ} (ha : 0 < a)
    (hc : CenteredAt A (Real.exp a)) :
    ∀ x : ℝ, 0 < x → A.J x = Cost.Jcost x := by
  let H : ℝ → ℝ := fun t => A.J (Real.exp t) + 1
  have hz : H 0 = 1 := by simp [H, A.unit_norm]
  have evenH (t s : ℝ) : H (t - s) = H (s + -t) := by
    unfold H
    rw [show s + -t = -(t - s) by ring, Real.exp_neg,
      ← A.reciprocal_sym _ (Real.exp_pos _)]
  have h : TwoShifts.Row H a (H a) := by
    intro t
    rw [add_comm t a, evenH]
    simp only [H, Real.exp_add]
    linarith [hc t]
  have hc' : 1 ≤ H a := le_add_of_nonneg_left (nonneg A (Real.exp_pos a))
  have spine (n : ℕ) : CenteredAt A (Real.exp (n * a)) := by
    intro t
    have d0 : TwoShifts.defect H t 0 = 0 := by simp [TwoShifts.defect, hz, two_mul]
    have da : TwoShifts.defect H t a = 0 := by
      unfold TwoShifts.defect
      rw [h t]
      ring
    have d : TwoShifts.defect H t (n * a) = 0 := by
      simpa only [Int.cast_natCast, zero_add] using
        ((h.defect_row t).integer hc' d0 (n:ℤ)).2 (by rwa [zero_add])
    unfold TwoShifts.defect at d
    rw [add_comm t, evenH] at d
    simp only [H, Real.exp_add] at d
    linarith
  apply cofinal_canonical
  intro x
  obtain ⟨n,hn⟩ := exists_nat_gt (Real.log (|x| + 1) / a)
  refine ⟨_,?_,spine n⟩
  have hh := Real.exp_lt_exp.mpr ((div_lt_iff₀ ha).mp hn)
  rw [Real.exp_log (by positivity)] at hh
  linarith [le_abs_self x]

/-- The extra comparison law can be confined to the row indexed by
cost one. Midpoints must be preserved for all nonnegative pairs there.
The value at the pair (1,1) is specified separately. -/
theorem one_row_iff (A : AdmissibleCost) (S : ContextualSubstitutivity A.J) :
    (∀ x : ℝ, 0 < x → A.J x = Cost.Jcost x) ↔
      Midpoints (S.combiner 1) ∧ S.combiner 1 1 = 6 := by
  constructor
  · intro h
    obtain ⟨_,_,_,hm,_,hd⟩ := (fixed_steps_iff A S).mp h
    exact ⟨hm,hd⟩
  rintro ⟨hm,hd⟩
  obtain ⟨a,ha,he⟩ := unit_step A
  apply one_center A ha
  intro t
  have hp := Real.exp_pos t
  have hx := Real.exp_pos a
  have ck := S.factors _ _ hp hx
  rw [he, midpoint_formula A S hm hd zero_le_one (nonneg A hp) hm] at ck
  rw [Real.exp_neg, ← div_eq_mul_inv, swap A hx hp, he]
  linarith [ck]

end
end RecognitionPhysics.Derivation.Foundation.AttainedCosts
