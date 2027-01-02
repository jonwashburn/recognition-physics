import RecognitionPhysics.Derivation.ConstantsOfNature.NeutrinoKnownMassSum

noncomputable section

namespace RecognitionPhysics.Derivation.ConstantsOfNature.NeutrinoMassExample

open RecognitionPhysics.ConstantsOfNature.NeutrinoReadout
open NeutrinoGapRay NeutrinoWeightTotal NeutrinoWeightRange NeutrinoMassRange
open NeutrinoMassCandidates NeutrinoMassSystem NeutrinoMassRegion NeutrinoFeasibility

/-- A symbolic family of interval data with equal weights. -/
def equalWeights : Weights := fun _ => 1 / 3

def family (A B : ℝ) :=
  Joint (fun _ _ => -B) (fun _ _ => B) equalWeights (A / 3) (B / 3)

theorem normalized : ConvexWeights equalWeights := by
  constructor
  · norm_num [total, equalWeights, Fin.sum_univ_succ]
  · intro i
    norm_num [equalWeights]

theorem family_iff (A B : ℝ) (s : SquaredSpectrum) :
    family A B s ↔ (∀ i, 0 ≤ s i) ∧ A ≤ (∑ i, s i) ∧ (∑ i, s i) ≤ B := by
  have he : endpointSquared equalWeights s = (1 / 3) * ∑ i, s i := by
    rw [endpointSquared, Finset.mul_sum]
    rfl
  constructor
  · rintro ⟨hn, _, hl, hu⟩
    rw [he] at hl hu
    exact ⟨hn, by linarith only [hl], by linarith only [hu]⟩
  · rintro ⟨hn, hl, hu⟩
    refine ⟨hn, ?_, by rw [he]; linarith only [hl], by rw [he]; linarith only [hu]⟩
    have hb (i : Fin 3) : s i ≤ B :=
      (Finset.single_le_sum (fun j _ => hn j) (Finset.mem_univ i)).trans hu
    intro i j
    unfold gap
    exact ⟨by linarith only [hn i, hb j], by linarith only [hb i, hn j]⟩

def point (i : Fin 3) (x : ℝ) : SquaredSpectrum := fun j => if j = i then x else 0

theorem point_sum (i : Fin 3) (x : ℝ) : (∑ j, point i x j) = x := by
  simp [point]

theorem point_nonneg (i : Fin 3) {x : ℝ} (hx : 0 ≤ x) (j : Fin 3) : 0 ≤ point i x j := by
  unfold point
  split_ifs <;> simp [hx]

theorem individual_iff {A B : ℝ} (hab : A ≤ B) (i : Fin 3) (x : ℝ) :
    (∃ s, family A B s ∧ s i = x) ↔ 0 ≤ x ∧ x ≤ B := by
  constructor
  · rintro ⟨s, h, rfl⟩
    obtain ⟨hn, _, hu⟩ := (family_iff A B s).mp h
    exact ⟨hn i, (Finset.single_le_sum (fun j _ => hn j) (Finset.mem_univ i)).trans hu⟩
  · rintro ⟨hl, hu⟩
    obtain ⟨j, hj⟩ := exists_ne i
    let s := point i x + point j (B - x)
    have he : (∑ k, s k) = B := by
      simp only [s, Pi.add_apply, Finset.sum_add_distrib, point_sum]
      ring
    refine ⟨s, (family_iff A B s).mpr ⟨fun k =>
      add_nonneg (point_nonneg i hl k) (point_nonneg j (sub_nonneg.mpr hu) k),
      hab.trans he.ge, he.le⟩, ?_⟩
    simp [s, point, Ne.symm hj]

theorem incompatible_corners {A B : ℝ} (ha : 0 < A) (hab : A ≤ B) :
    ¬ family A B (fun _ => 0) ∧ ¬ family A B (fun _ => B) := by
  constructor
  · intro h
    have hn := ((family_iff A B _).mp h).2.1
    norm_num at hn
    linarith
  · intro h
    have hn := ((family_iff A B _).mp h).2.2
    norm_num at hn
    linarith

theorem sum_bounds {A B : ℝ} (ha : 0 ≤ A) (hab : A ≤ B)
    {s : SquaredSpectrum} (hs : family A B s) :
    Real.sqrt A ≤ massSum s ∧ massSum s ≤ Real.sqrt (3 * B) := by
  obtain ⟨hn, hl, hu⟩ := (family_iff A B s).mp hs
  let m := masses s
  have he (i : Fin 3) : m i ^ 2 = s i := Real.sq_sqrt (hn i)
  have hp (i : Fin 3) : 0 ≤ m i := Real.sqrt_nonneg _
  have hsum : massSum s = m 0 + (m 1 + m 2) := by
    simp [massSum, m, Fin.sum_univ_succ]
  have ht : (∑ i, s i) = m 0 ^ 2 + (m 1 ^ 2 + m 2 ^ 2) := by
    rw [he, he, he]
    simp [Fin.sum_univ_succ]
  rw [ht] at hl hu
  rw [hsum]
  have hb := ha.trans hab
  constructor
  · nlinarith only [hl, Real.sq_sqrt ha, Real.sqrt_nonneg A, hp 0, hp 1, hp 2,
      mul_nonneg (hp 0) (hp 1), mul_nonneg (hp 0) (hp 2), mul_nonneg (hp 1) (hp 2)]
  · nlinarith only [hu, Real.sq_sqrt (show 0 ≤ 3 * B by positivity), Real.sqrt_nonneg (3 * B),
      hp 0, hp 1, hp 2, sq_nonneg (m 0 - m 1), sq_nonneg (m 0 - m 2), sq_nonneg (m 1 - m 2)]

theorem example_sum_iff {A B : ℝ} (ha : 0 ≤ A) (hab : A ≤ B) (m : ℝ) :
    (∃ s, family A B s ∧ massSum s = m) ↔ Real.sqrt A ≤ m ∧ m ≤ Real.sqrt (3 * B) := by
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact sum_bounds ha hab hs
  · rintro ⟨hl, hu⟩
    let p := point 0 A
    let q : SquaredSpectrum := fun _ => B / 3
    have hb := ha.trans hab
    have hp : family A B p := by
      rw [family_iff, show (∑ i, p i) = A from point_sum _ _]
      exact ⟨point_nonneg _ ha, le_rfl, hab⟩
    have hq : family A B q := by
      have e : (∑ i, q i) = B := by simp [q]; ring
      rw [family_iff, e]
      exact ⟨fun _ => by unfold q; positivity, hab, le_rfl⟩
    have ep : massSum p = Real.sqrt A := by
      simp [massSum, masses, p, point, Fin.sum_univ_succ]
    have eq : massSum q = Real.sqrt (3 * B) := by
      simp only [massSum, masses, q, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty,
        add_zero]
      nlinarith only [Real.sq_sqrt (show 0 ≤ B / 3 by positivity),
        Real.sq_sqrt (show 0 ≤ 3 * B by positivity), Real.sqrt_nonneg (B / 3),
        Real.sqrt_nonneg (3 * B)]
    have hw : total equalWeights ≠ 0 := normalized.1.trans_ne one_ne_zero
    unfold family at hp hq
    obtain ⟨r, hr, ht, he⟩ := sum_intermediate (ep.le.trans hl) (hu.trans eq.ge)
    have h := region_blend ((system_iff _ _ _ _ _ p).mpr ⟨hp, response_cap hw hp⟩)
      ((system_iff _ _ _ _ _ q).mpr ⟨hq, response_cap hw hq⟩) hr ht
    exact ⟨_, ((system_iff _ _ _ _ _ _).mp h).1, he⟩

end RecognitionPhysics.Derivation.ConstantsOfNature.NeutrinoMassExample
