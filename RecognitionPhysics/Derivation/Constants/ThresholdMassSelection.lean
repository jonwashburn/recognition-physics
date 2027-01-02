import RecognitionPhysics.Derivation.Constants.ThresholdMassRatio

/-! # Feasibility and identification by a supplied mass

One positive pair of masses suffices to test a whole family. Existence
for that pair reduces to a cut in the original additive reading. All
remaining targets must have the same proportionality to their inputs.
-/

namespace RecognitionPhysics.Derivation.Constants.RecognitionLength

open RSNativeUnits JointCalibration NativeScaleCompatibility ElectronGravityInvariant
open Derivation

noncomputable section

variable {H : Type*} [AddCommGroup H]

theorem threshold_mass_unique {L : H →+ ℝ} {e : H} {b m u : ℝ}
    (hb : Balanced b (L e)) (hm : 0 < m) (hu : 0 < u)
    {p q : (H →+ ℝ) × ExternalCalibration}
    (hp : ThresholdFit b L e m u p) (hq : ThresholdFit b L e m u q) : p = q := by
  obtain ⟨M,a⟩ := p
  obtain ⟨N,d⟩ := q
  have e : N = M := (reading_from_mass hb hm hu hq).trans (reading_from_mass hb hm hu hp).symm
  subst N
  exact Prod.ext rfl ((pair_for_each hb hp.1).unique hp.2.1 hq.2.1)

theorem threshold_mass_iff {L : H →+ ℝ} {e : H} {b m u : ℝ}
    (hb : Balanced b (L e)) (hm : 0 < m) (hu : 0 < u) :
    (∃! p, ThresholdFit b L e m u p) ↔ Cut L e (L e / Real.sqrt (massFactor m u)) := by
  let w := Real.sqrt (massFactor m u)
  have hw : 0 < w := Real.sqrt_pos.mpr (massFactor_pos hm hu)
  have hp := div_pos hb.1 hw
  constructor
  · rintro ⟨⟨M,a⟩,h,_⟩
    apply (cut_iff hb hp).mp
    rw [← reading_from_mass hb hm hu h]
    exact h.1
  intro c
  let M := byCut L (L e / w)
  have hM : ThresholdAgreement b L M := (cut_iff hb hp).mpr c
  obtain ⟨a,hf,_⟩ := pair_for_each hb hM
  have eq : M e = w := by
    change L e / (L e / w) = w
    have he := hb.1
    field_simp
  have k : ThresholdFit b L e m u (M,a) :=
    ⟨hM,hf,(length_from_mass hm hu (threshold_preserves hb hM e hb.1) hf).mpr eq⟩
  exact ⟨(M,a),k,fun _ t => threshold_mass_unique hb hm hu t k⟩

/-- A single positive comparison identifies the joint calibration.
Further comparisons impose cross-product identities with that comparison. -/
theorem threshold_family_iff {ι : Type*} {L : H →+ ℝ} {e : H} {b : ℝ}
    (hb : Balanced b (L e)) (m u : ι → ℝ) (i : ι) (hm : 0 < m i) (hu : 0 < u i) :
    (∃! p, ∀ j, ThresholdFit b L e (m j) (u j) p) ↔
      Cut L e (L e / Real.sqrt (massFactor (m i) (u i))) ∧
        ∀ j, u i * m j = u j * m i := by
  have products (a : ExternalCalibration) (j : ι) :
      to_kg a (m i) * m j = to_kg a (m j) * m i := by
    rw [to_kg,to_kg]
    ring
  constructor
  · rintro ⟨p,h,_⟩
    refine ⟨(threshold_mass_iff hb hm hu).mp ⟨p,h i,fun _ t =>
      threshold_mass_unique hb hm hu t (h i)⟩,?_⟩
    intro j
    rw [← (h i).2.2,← (h j).2.2,products]
  rintro ⟨c,k⟩
  obtain ⟨p,h,t⟩ := (threshold_mass_iff hb hm hu).mpr c
  refine ⟨p,?_,fun _ f => t _ (f i)⟩
  intro j
  refine ⟨h.1,h.2.1,mul_right_cancel₀ (ne_of_gt hm) ?_⟩
  rw [← products,h.2.2,k]

theorem threshold_squares {L M : H →+ ℝ} {e : H} {b : ℝ}
    (hb : Balanced b (L e)) (h : ThresholdAgreement b L M) :
    1/4 < M e ^ 2 ∧ M e ^ 2 ≤ 1 := by
  have d := (threshold_iff hb).mp h
  have lo := (d (e+e)).mp (by rw [map_add]; linarith [hb.1])
  rw [map_add] at lo
  have hi : M e ≤ 1 := le_of_not_gt (fun z => lt_irrefl _ ((d e).mpr z))
  constructor <;> nlinarith

theorem factor_bounds {L : H →+ ℝ} {e : H} {b m u : ℝ}
    (hb : Balanced b (L e)) (hm : 0 < m) (hu : 0 < u)
    {p : (H →+ ℝ) × ExternalCalibration} (h : ThresholdFit b L e m u p) :
    1/4 < massFactor m u ∧ massFactor m u ≤ 1 := by
  rw [(converted_iff hm hu h.2.1).mp h.2.2]
  exact threshold_squares hb h.1

theorem fine_mass_iff {L : H →+ ℝ} {e : H} {b m u : ℝ}
    (hb : Balanced b (L e)) (hf : Fine L) (hm : 0 < m) (hu : 0 < u) :
    (∃! p, ThresholdFit b L e m u p) ↔ massFactor m u = 1 := by
  constructor
  · rintro ⟨p,h,_⟩
    have d : p.1 e = 1 := (step_forced_iff hb).mpr hf _ h.1
    rw [(converted_iff hm hu h.2.1).mp h.2.2,d,one_pow]
  intro d
  rw [threshold_mass_iff hb hm hu,d,Real.sqrt_one,div_one]
  exact ⟨le_rfl,fun _ h => lt_add_of_pos_right _ h⟩

theorem integer_mass_iff {m u : ℝ} (hm : 0 < m) (hu : 0 < u) :
    (∃! p, ThresholdFit LambdaRecDerivation.J_bit_normalized integerLength 1 m u p) ↔
      1/4 < massFactor m u ∧ massFactor m u ≤ 1 := by
  constructor
  · rintro ⟨p,h,_⟩
    exact factor_bounds integer_balance hm hu h
  rintro ⟨lo,hi⟩
  have s : 1/2 < Real.sqrt (massFactor m u) ∧ Real.sqrt (massFactor m u) ≤ 1 := by
    rw [Real.lt_sqrt (by norm_num), Real.sqrt_le_iff]
    exact ⟨by linarith, by norm_num, by linarith⟩
  obtain ⟨M,hM,h⟩ := (integer_readout_iff _).mpr s
  obtain ⟨a,k,_⟩ := pair_for_each integer_balance hM
  have t : ThresholdFit LambdaRecDerivation.J_bit_normalized integerLength 1 m u (M,a) :=
    ⟨hM,k,(length_from_mass hm hu (threshold_preserves integer_balance hM 1 integer_balance.1) k).mpr h⟩
  exact ⟨(M,a),t,fun _ v => threshold_mass_unique integer_balance hm hu v t⟩

end
end RecognitionPhysics.Derivation.Constants.RecognitionLength
