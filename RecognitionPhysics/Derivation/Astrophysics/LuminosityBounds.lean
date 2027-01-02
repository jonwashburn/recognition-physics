import RecognitionPhysics.Derivation.Astrophysics.LuminosityProfile

/-!
# Sharp bounds from three independent error allowances

Each log density may vary in its own closed interval. Every combination
in that box is allowed. The bend is a linear function of the log readings.
-/

noncomputable section

namespace RecognitionPhysics.Derivation.Astrophysics.LuminosityBounds

open Real LuminosityProfile

def within (x q e : ℝ × ℝ × ℝ) : Prop :=
  |x.1 - q.1| ≤ e.1 ∧ |x.2.1 - q.2.1| ≤ e.2.1 ∧ |x.2.2 - q.2.2| ≤ e.2.2

def valid (e : ℝ × ℝ × ℝ) := 0 ≤ e.1 ∧ 0 ≤ e.2.1 ∧ 0 ≤ e.2.2

def width (u v : ℝ) (e : ℝ × ℝ × ℝ) :=
  (log v - log u) * e.1 + log v * e.2.1 + log u * e.2.2

theorem width_nonneg {u v : ℝ} (hu : 1 < u) (hv : u < v)
    {e : ℝ × ℝ × ℝ} (he : valid e) : 0 ≤ width u v e := by
  have hm := Real.log_lt_log (zero_lt_one.trans hu) hv
  exact add_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr hm.le) he.1)
    (mul_nonneg (Real.log_pos (hu.trans hv)).le he.2.1))
    (mul_nonneg (Real.log_pos hu).le he.2.2)

theorem bend_bound {u v : ℝ} (hu : 1 < u) (hv : u < v)
    {x q e : ℝ × ℝ × ℝ} (h : within x q e) :
    |bend u v x - bend u v q| ≤ width u v e := by
  have hm := sub_nonneg.mpr (Real.log_lt_log (zero_lt_one.trans hu) hv).le
  have hl := (Real.log_pos hu).le
  have hr := (Real.log_pos (hu.trans hv)).le
  obtain ⟨ha,hb,hc⟩ := h
  rw [abs_le] at ha hb hc ⊢
  unfold bend width
  constructor
  · linarith [mul_le_mul_of_nonneg_left ha.2 hm, mul_le_mul_of_nonneg_left hb.1 hr,
      mul_le_mul_of_nonneg_left hc.2 hl]
  · linarith [mul_le_mul_of_nonneg_left ha.1 hm, mul_le_mul_of_nonneg_left hb.2 hr,
      mul_le_mul_of_nonneg_left hc.1 hl]

/-- Move the middle coordinate one way and both endpoints the other way. -/
def tilt (q e : ℝ × ℝ × ℝ) (k : ℝ) :=
  (q.1 - k * e.1, q.2.1 + k * e.2.1, q.2.2 - k * e.2.2)

theorem tilt_bend (u v : ℝ) (q e : ℝ × ℝ × ℝ) (k : ℝ) :
    bend u v (tilt q e k) = bend u v q + k * width u v e := by
  simp only [bend, tilt, width]
  ring

theorem tilt_within {e : ℝ × ℝ × ℝ} (he : valid e)
    (q : ℝ × ℝ × ℝ) {k : ℝ} (hk : |k| ≤ 1) : within (tilt q e k) q e := by
  have small {x : ℝ} (hx : 0 ≤ x) : |k * x| ≤ x := by
    rw [abs_mul, abs_of_nonneg hx]
    simpa using mul_le_mul_of_nonneg_right hk hx
  simp only [within, tilt, sub_right_comm _ _ q.1, sub_right_comm _ _ q.2.2,
    sub_self, zero_sub, abs_neg, add_sub_cancel_left]
  exact ⟨small he.1, small he.2.1, small he.2.2⟩

theorem multiplier {x w : ℝ} (h : |x| ≤ w) : ∃ k : ℝ, |k| ≤ 1 ∧ k * w = x := by
  rcases (abs_nonneg x).trans h |>.eq_or_lt with he|hw
  · have h0 : x = 0 := abs_nonpos_iff.mp (h.trans he.ge)
    exact ⟨0, by norm_num, by rw [zero_mul,h0]⟩
  · refine ⟨x / w, ?_, div_mul_cancel₀ _ hw.ne.symm⟩
    rw [abs_div, abs_of_pos hw, div_le_iff₀ hw, one_mul]
    exact h

/-- For a specified inverse cutoff the bound is attained, including
points where one or all three error bars are zero. -/
theorem range_iff {u v : ℝ} (hu : 1 < u) (hv : u < v)
    (q : ℝ × ℝ × ℝ) {e : ℝ × ℝ × ℝ} (he : valid e) (b : ℝ) :
    (∃ p : ℝ × ℝ × ℝ, p.2.2 = b ∧ within (sample u v p) q e) ↔
      |det u v * b - bend u v q| ≤ width u v e := by
  constructor
  · rintro ⟨p,rfl,h⟩
    rw [← bend_sample]
    exact bend_bound hu hv h
  · intro h
    obtain ⟨k,hk,heq⟩ := multiplier h
    let t := tilt q e k
    have ht : det u v * b = bend u v t := by
      rw [show t = tilt q e k from rfl, tilt_bend, heq]
      ring
    refine ⟨(t.1,slope u t b,b),rfl,?_⟩
    rw [(fit_iff hu v (t.1, slope u t b, b) t).mpr ⟨rfl,rfl,ht⟩]
    exact tilt_within he q hk

theorem possible_iff {u v : ℝ} (hu : 1 < u) (hv : u < v)
    (q : ℝ × ℝ × ℝ) {e : ℝ × ℝ × ℝ} (he : valid e) :
    (∃ p : ℝ × ℝ × ℝ, 0 < p.2.2 ∧ within (sample u v p) q e) ↔
    0 < bend u v q + width u v e := by
  constructor
  · rintro ⟨p,hp,hw⟩
    have h := (abs_le.mp ((range_iff hu hv q he p.2.2).mp ⟨p,rfl,hw⟩)).2
    linarith [mul_pos (det_pos hu hv) hp]
  · intro h
    have hd := det_pos hu hv
    let b := (bend u v q + width u v e) / det u v
    have hp : 0 < b := div_pos h hd
    have hb : |det u v * b - bend u v q| ≤ width u v e := by
      rw [show det u v * b = bend u v q + width u v e from mul_div_cancel₀ (bend u v q + width u v e) hd.ne.symm,
        add_sub_cancel_left, abs_of_nonneg (width_nonneg hu hv he)]
    obtain ⟨p,heq,hw⟩ := (range_iff hu hv q he b).mpr hb
    exact ⟨p, heq.symm ▸ hp, hw⟩

theorem equal_width (u v r : ℝ) : width u v (r,r,r) = 2 * log v * r := by
  simp only [width]
  ring

end RecognitionPhysics.Derivation.Astrophysics.LuminosityBounds

end
