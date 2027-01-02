import RecognitionPhysics.Derivation.Constants.CalibrationTriples
import RecognitionPhysics.Derivation.Constants.ThreeAnchorMinimum

/-! The public action, gravity and tick ratios instantiate the interval
criterion. Their nominal values show that two rows do not suffice. -/

noncomputable section

namespace RecognitionPhysics.Derivation.Constants.JointCalibration

open RSNativeUnits NormalizationCalibration NativeScaleCompatibility

open Derivation Dimensions CalibrationInvariants

def nativeRows (X Y T : Band) : Fin 3 → Reading :=
  ![⟨dim_hbar, hbar / hbar_codata, div_pos hbar_pos hbar_codata_pos, X⟩,
    ⟨dim_G, G / G_codata, div_pos G_pos G_codata_pos, Y⟩,
    ⟨dim_T, 1 / Derivation.tau0, div_pos zero_lt_one Derivation.tau0_pos, T⟩]

theorem native_passes (X Y T : Band) (a : ExternalCalibration) :
    (passes (nativeRows X Y T 0) a ↔ X.Accepts (actionRatio a)) ∧
    (passes (nativeRows X Y T 1) a ↔ Y.Accepts (gravityRatio a)) ∧
    (passes (nativeRows X Y T 2) a ↔ T.Accepts (tickRatio a)) := by
  refine ⟨?_, ?_, ?_⟩
  · change X.Accepts (hbar / hbar_codata * action a) ↔ _
    rw [div_mul_eq_mul_div, actionRatio]
  · change Y.Accepts (G / G_codata * gravitation a) ↔ _
    rw [div_mul_eq_mul_div, gravityRatio]
  · change T.Accepts (1 / Derivation.tau0 * factor dim_T a) ↔ _
    simp [factor, scale, dim_T, tickRatio, div_eq_mul_inv, mul_comm]

theorem native_table_iff (X Y T : Band) :
    (∃ a, ∀ i, passes (nativeRows X Y T i) a) ↔
      X.lo * Y.lo ≤ (balancedRatio * T.hi) ^ 2 ∧
      (balancedRatio * T.lo) ^ 2 ≤ X.hi * Y.hi := by
  rw [← three_bands]
  constructor
  · rintro ⟨a, h⟩
    obtain ⟨hx, hy, ht⟩ := native_passes X Y T a
    exact ⟨a, hx.mp (h 0), hy.mp (h 1), ht.mp (h 2)⟩
  · rintro ⟨a, hx, hy, ht⟩
    obtain ⟨ha, hg, hs⟩ := native_passes X Y T a
    refine ⟨a, ?_⟩
    intro i
    fin_cases i
    · exact ha.mpr hx
    · exact hg.mpr hy
    · exact hs.mpr ht

def nominal : Band := ⟨1, 1, zero_lt_one, le_rfl⟩

def nominalRows : Fin 3 → Reading := nativeRows nominal nominal nominal

theorem nominal_passes (a : ExternalCalibration) :
    (passes (nominalRows 0) a ↔ actionRatio a = 1) ∧
    (passes (nominalRows 1) a ↔ gravityRatio a = 1) ∧
    (passes (nominalRows 2) a ↔ tickRatio a = 1) := by
  have h (x : ℝ) : nominal.Accepts x ↔ x = 1 :=
    ⟨fun hx => le_antisymm hx.2 hx.1, fun hx => ⟨hx.ge, hx.le⟩⟩
  obtain ⟨hx, hy, ht⟩ := native_passes nominal nominal nominal a
  exact ⟨hx.trans (h _), hy.trans (h _), ht.trans (h _)⟩

theorem two_insufficient :
    (∀ I : Finset (Fin 3), I.card ≤ 2 → ∃ a, ∀ i ∈ I, passes (nominalRows i) a) ∧
    ¬ ∃ a, ∀ i, passes (nominalRows i) a := by
  constructor
  · intro I hc
    have hmiss : ∃ i, i ∉ I := by
      by_contra! h
      have he : I = Finset.univ := Finset.ext fun i => iff_of_true (h i) (Finset.mem_univ i)
      simp [he] at hc
    obtain ⟨j, hj⟩ := hmiss
    have ho : (0 : ℝ) < 1 := zero_lt_one
    fin_cases j
    · obtain ⟨a, ⟨hg, ht⟩, _⟩ := gravity_tick_unique ho ho
      refine ⟨a, ?_⟩
      intro i hi
      fin_cases i
      · exact (hj hi).elim
      · exact (nominal_passes a).2.1.mpr hg
      · exact (nominal_passes a).2.2.mpr ht
    · obtain ⟨a, ⟨ha, ht⟩, _⟩ := action_tick_unique ho ho
      refine ⟨a, ?_⟩
      intro i hi
      fin_cases i
      · exact (nominal_passes a).1.mpr ha
      · exact (hj hi).elim
      · exact (nominal_passes a).2.2.mpr ht
    · obtain ⟨a, ⟨ha, hg⟩, _⟩ := unique_pair ho ho
      refine ⟨a, ?_⟩
      intro i hi
      fin_cases i
      · exact (nominal_passes a).1.mpr ha
      · exact (nominal_passes a).2.1.mpr hg
      · exact (hj hi).elim
  · rintro ⟨a, h⟩
    obtain ⟨hx, hy, ht⟩ := nominal_passes a
    have he := joint_bound a
    rw [jointError, tickError, worstRelativeError, hx.mp (h 0), hy.mp (h 1), ht.mp (h 2),
      sub_self, abs_zero, max_self, max_self] at he
    linarith [joint_interval.1]


end RecognitionPhysics.Derivation.Constants.JointCalibration

end
