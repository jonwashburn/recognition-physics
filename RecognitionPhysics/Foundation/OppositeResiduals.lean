import RecognitionPhysics.Foundation.ObservableComparisons

namespace RecognitionPhysics.Foundation.OppositeResiduals

open NativeReporting

noncomputable section

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

def energy (Q : E → ℝ) (u v : E) (a b : ℝ) (z : ℂ) :=
  Q ((a : ℂ) • u + (z * (b : ℂ)) • v)

def contrast (Q : E → ℝ) (u v : E) (κ a b : ℝ) :=
  (κ / 2) * (energy Q u v a b Complex.I - energy Q u v a b 1)

def meter (Q : E → ℝ) (u v : E) (κ a b : ℝ) :=
  ratioMeter (energy Q u v a b 1) (contrast Q u v κ a b)

def Reports (Q : E → ℝ) (u v : E) (κ : ℝ) (cost : ℝ → ℝ) : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b →
    0 < contrast Q u v κ a b ∧ cost ((a : ℝ) / b) = meter Q u v κ a b

variable {Q : E → ℝ} (hscale : ∀ (z : ℂ) (x : E), Q (z • x) = Complex.normSq z * Q x)
    (hpos : ∀ x : E, x ≠ 0 → 0 < Q x)

include hscale in
theorem phase_energy (u : E) (a b : ℝ) (z : ℂ) (hz : Complex.normSq z = 1) :
    energy Q u (-u) a b z = (a ^ 2 + b ^ 2 - 2 * a * b * z.re) * Q u := by
  rw [energy, smul_neg, ← sub_eq_add_neg, ← sub_smul, hscale,
    normSq_operand_difference a b z hz]

include hscale in
theorem opposite_contrast (u : E) (κ a b : ℝ) :
    contrast Q u (-u) κ a b = κ * a * b * Q u := by
  rw [contrast, phase_energy hscale u a b Complex.I (by norm_num [Complex.normSq_apply]),
    phase_energy hscale u a b 1 (by norm_num), Complex.I_re, Complex.one_re]
  ring

include hscale hpos in
theorem normalized_meter {u : E} (hu : u ≠ 0) {κ a b : ℝ}
    (hk : 0 < κ) (ha : 0 < a) (hb : 0 < b) :
    0 < contrast Q u (-u) κ a b ∧ (κ / 2) * meter Q u (-u) κ a b = Jcost (a / b) := by
  have hq := hpos u hu
  constructor
  · rw [opposite_contrast hscale]
    positivity
  · rw [meter, ratioMeter, phase_energy hscale u a b 1 (by norm_num), Complex.one_re,
      opposite_contrast hscale, Jcost, inv_div]
    field_simp

include hscale hpos in
theorem balance_iff {u v : E} {κ : ℝ} (hk : 0 < κ) :
    (0 < contrast Q u v κ 1 1 ∧ meter Q u v κ 1 1 = 0) ↔ u ≠ 0 ∧ v = -u := by
  constructor
  · rintro ⟨hc, hm⟩
    have hzero := (div_eq_zero_iff.mp hm).resolve_right hc.ne.symm
    have hsum : u + v = 0 := by
      by_contra hn
      have hq := hpos (u + v) hn
      simp only [energy, Complex.ofReal_one, one_mul, one_smul] at hzero
      exact hq.ne.symm hzero
    have hv : v = -u := by
      rw [add_comm] at hsum
      exact eq_neg_of_add_eq_zero_left hsum
    refine ⟨?_, hv⟩
    rw [hv, opposite_contrast hscale] at hc
    intro hz
    have hq0 : Q 0 = 0 := by simpa using hscale 0 0
    simp [hz, hq0] at hc
  · rintro ⟨hu, rfl⟩
    obtain ⟨hc, hm⟩ := normalized_meter hscale hpos hu hk zero_lt_one zero_lt_one
    norm_num [Jcost] at hm
    exact ⟨hc, hm.resolve_left hk.ne.symm⟩

include hscale hpos in
theorem same_meter {u : E} (hu : u ≠ 0) {κ a b : ℝ}
    (hk : 0 < κ) (ha : 0 < a) (hb : 0 < b) :
    meter Q u (-u) κ a b = ratioMeter (encodedEnergy a b 1) (unitProgram κ a b) := by
  apply mul_left_cancel₀ (show κ / 2 ≠ 0 by positivity)
  exact (normalized_meter hscale hpos hu hk ha hb).2.trans (meter_eq_jcost hk ha hb).symm

include hscale hpos in
theorem reports_iff {u v : E} {κ : ℝ} {cost : ℝ → ℝ} (hk : 0 < κ) :
    (Reports Q u v κ cost ∧ cost 1 = 0) ↔
      u ≠ 0 ∧ v = -u ∧ ReportsNativeLinear cost κ := by
  constructor
  · rintro ⟨hr, h₀⟩
    have hbal := hr 1 1 Nat.one_pos Nat.one_pos
    simp only [Nat.cast_one, div_one, h₀] at hbal
    obtain ⟨hu, hv⟩ := (balance_iff hscale hpos hk).mp ⟨hbal.1, hbal.2.symm⟩
    subst v
    refine ⟨hu, rfl, ?_⟩
    intro a b ha hb
    exact (hr a b ha hb).2.trans (same_meter hscale hpos hu hk
      (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr hb))
  · rintro ⟨hu, rfl, hr⟩
    refine ⟨?_, ObservableComparisons.balanced_report hk hr⟩
    intro a b ha hb
    have ha₁ : 0 < (a : ℝ) := Nat.cast_pos.mpr ha
    have hb₁ : 0 < (b : ℝ) := Nat.cast_pos.mpr hb
    exact ⟨(normalized_meter hscale hpos hu hk ha₁ hb₁).1,
      (hr a b ha hb).trans (same_meter hscale hpos hu hk ha₁ hb₁).symm⟩

theorem signal_positive {N : ℕ} [NeZero N] (f : Signal N) (hf : f ≠ 0) :
    0 < squaredNorm f := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hf
  have hp : 0 < Complex.normSq (f i) := Complex.normSq_pos.mpr hi
  exact hp.trans_le (Finset.single_le_sum (f := fun j => Complex.normSq (f j))
    (fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ i))

theorem native_energy (a b : ℝ) (z : ℂ) :
    energy squaredNorm (residual sourceLeft) (residual sourceRight) a b z =
      encodedEnergy a b z := by
  rw [energy, encodedEnergy, encode, map_add, map_smul, map_smul]

theorem native_contrast (κ a b : ℝ) :
    contrast squaredNorm (residual sourceLeft) (residual sourceRight) κ a b =
      unitProgram κ a b := by
  rw [contrast, native_energy, native_energy, unitProgram, neg_one_mul, sub_eq_add_neg]

theorem native_instance {κ a b : ℝ} (hk : 0 < κ) (ha : 0 < a) (hb : 0 < b) :
    0 < unitProgram κ a b ∧
      (κ / 2) * ratioMeter (encodedEnergy a b 1) (unitProgram κ a b) = Jcost (a / b) := by
  have h := normalized_meter squaredNorm_smul signal_positive residual_nonzero hk ha hb
  rw [← residual_opposite, meter, native_energy, native_contrast] at h
  exact h

theorem native_reports {κ : ℝ} (hk : 0 < κ) (cost : ℝ → ℝ) :
    Reports squaredNorm (residual sourceLeft) (residual sourceRight) κ cost ↔
      ReportsNativeLinear cost κ := by
  simp only [Reports, ReportsNativeLinear, meter, native_energy, native_contrast]
  constructor
  · exact fun h a b ha hb => (h a b ha hb).2
  · exact fun h a b ha hb =>
      ⟨(native_instance hk (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr hb)).1, h a b ha hb⟩

end

end RecognitionPhysics.Foundation.OppositeResiduals
