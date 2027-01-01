import RecognitionPhysics.Derivation.Cost

namespace RecognitionPhysics.Derivation
namespace Cost

noncomputable def jcostSublevelLo (c : ℝ) : ℝ :=
  (1 + c) - Real.sqrt (c * (c + 2))

noncomputable def jcostSublevelHi (c : ℝ) : ℝ :=
  (1 + c) + Real.sqrt (c * (c + 2))

lemma jcostSublevel_disc_nonneg {c : ℝ} (hc : 0 ≤ c) :
    0 ≤ c * (c + 2) := by
  nlinarith

lemma jcostSublevelLo_le_hi (c : ℝ) :
    jcostSublevelLo c ≤ jcostSublevelHi c := by
  unfold jcostSublevelLo jcostSublevelHi
  linarith [Real.sqrt_nonneg (c * (c + 2))]

lemma jcostSublevel_product {c : ℝ} (hc : 0 ≤ c) :
    jcostSublevelLo c * jcostSublevelHi c = 1 := by
  unfold jcostSublevelLo jcostSublevelHi
  set s := Real.sqrt (c * (c + 2))
  have hs : s ^ 2 = c * (c + 2) :=
    Real.sq_sqrt (jcostSublevel_disc_nonneg hc)
  nlinarith

lemma jcostSublevel_factor {c x : ℝ} (hc : 0 ≤ c) :
    x ^ 2 - 2 * (1 + c) * x + 1 =
      (x - jcostSublevelLo c) * (x - jcostSublevelHi c) := by
  unfold jcostSublevelLo jcostSublevelHi
  set s := Real.sqrt (c * (c + 2))
  have hs : s ^ 2 = c * (c + 2) :=
    Real.sq_sqrt (jcostSublevel_disc_nonneg hc)
  ring_nf
  nlinarith

lemma Jcost_le_iff_sq_form {x c : ℝ} (hx : 0 < x) :
    Jcost x ≤ c ↔ (x - 1) ^ 2 / (2 * x) ≤ c := by
  rw [Jcost_eq_sq hx.ne']

lemma Jcost_le_iff_quad {x c : ℝ} (hx : 0 < x) :
    Jcost x ≤ c ↔ x ^ 2 - 2 * (1 + c) * x + 1 ≤ 0 := by
  have h2x : 0 < 2 * x := by positivity
  rw [Jcost_le_iff_sq_form hx]
  constructor
  · intro h
    have hsq : (x - 1) ^ 2 ≤ c * (2 * x) := (div_le_iff₀ h2x).mp h
    nlinarith
  · intro h
    have hsq : (x - 1) ^ 2 ≤ 2 * c * x := by nlinarith
    exact (div_le_iff₀ h2x).mpr (by nlinarith)

private lemma mul_nonpos_of_bounds {a b x : ℝ} (hab : a ≤ b)
    (h : (x - a) * (x - b) ≤ 0) : a ≤ x ∧ x ≤ b := by
  rcases (mul_nonpos_iff).mp h with hpos | hneg
  · exact ⟨sub_nonneg.mp hpos.1, sub_nonpos.mp hpos.2⟩
  · have hxle : x ≤ a := sub_nonpos.mp hneg.1
    have hlex : b ≤ x := sub_nonneg.mp hneg.2
    have heq : a = b := le_antisymm hab (le_trans hlex hxle)
    have hxeq : x = a := le_antisymm hxle (by linarith [hlex, heq])
    exact ⟨le_of_eq hxeq.symm, by linarith [hxeq, heq]⟩

theorem Jcost_le_iff_mem_sublevel {x c : ℝ} (hx : 0 < x) (hc : 0 ≤ c) :
    Jcost x ≤ c ↔
      jcostSublevelLo c ≤ x ∧ x ≤ jcostSublevelHi c := by
  have hlohi := jcostSublevelLo_le_hi c
  rw [Jcost_le_iff_quad hx, jcostSublevel_factor hc]
  constructor
  · exact mul_nonpos_of_bounds hlohi
  · intro h
    exact mul_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr h.1) (sub_nonpos.mpr h.2)

end Cost
end RecognitionPhysics.Derivation
