import RecognitionPhysics.Information.NESSConditionalIndependenceMeasure

namespace RecognitionPhysics.Derivation.Information.BoundaryFactors

open MeasureTheory
open scoped ENNReal
open RecognitionPhysics.Information.NESSConditionalIndependenceMeasure

noncomputable section

variable {Ω I B E L R : Type*} [MeasurableSpace Ω]

/-- Different microscopic labels may name the same outcome. Their masses add. -/
def ensemble [Fintype B] [Fintype L] [Fintype R] (x : B → L → R → Ω)
    (k : B → ℝ≥0∞) (f : B → L → ℝ≥0∞) (g : B → R → ℝ≥0∞) : Measure Ω :=
  ∑ b, ∑ l, ∑ r, (k b * f b l * g b r) • Measure.dirac (x b l r)

/-- Sum all microscopic labels giving a reading in the requested set. -/
def selected [Fintype L] (f : L → ℝ≥0∞) (u : L → I) (S : Set I) : ℝ≥0∞ :=
  ∑ l, S.indicator (fun _ => f l) (u l)

def slice (π : BlanketProjection Ω I B E) (b : B) (S : Set I) (T : Set E) : Set Ω :=
  {ω | π.blanket ω = b ∧ π.internal ω ∈ S ∧ π.external ω ∈ T}

variable [Fintype B] [Fintype L] [Fintype R]
  (x : B → L → R → Ω) (k : B → ℝ≥0∞) (f : B → L → ℝ≥0∞) (g : B → R → ℝ≥0∞)

theorem total_mass :
    ensemble x k f g Set.univ = ∑ b, k b * (∑ l, f b l) * ∑ r, g b r := by
  simp only [ensemble, Measure.finset_sum_apply, Measure.smul_apply, smul_eq_mul,
    measure_univ, mul_one, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

variable [MeasurableSingletonClass Ω]
  (π : BlanketProjection Ω I B E) (u : B → L → I) (v : B → R → E)
  (hb : ∀ b l r, π.blanket (x b l r) = b)
  (hi : ∀ b l r, π.internal (x b l r) = u b l)
  (he : ∀ b l r, π.external (x b l r) = v b r)

include hb hi he in
theorem slice_mass (b : B) (S : Set I) (T : Set E) :
    ensemble x k f g (slice π b S T) =
      k b * selected (f b) (u b) S * selected (g b) (v b) T := by
  classical
  simp only [ensemble, Measure.finset_sum_apply]
  rw [Finset.sum_eq_single b]
  · unfold selected
    rw [Finset.mul_sum _ _ (k b), Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases h : u b l ∈ S <;> by_cases j : v b r ∈ T <;>
      simp [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply, Set.indicator,
        slice, hb, hi, he, h, j]
  · intro a _ h
    simp [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply, Set.indicator, slice, hb, h]
  · simp

include hb hi he in
theorem marginals (i : I) (b : B) (e : E) :
    let μ := ensemble x k f g
    let F := selected (f b) (u b) {i}
    let G := selected (g b) (v b) {e}
    let A := ∑ l, f b l
    let C := ∑ r, g b r
    μ (atomSet π i b e) = k b * F * G ∧
    μ (internalBlanketSet π i b) = k b * F * C ∧
    μ (blanketExternalSet π b e) = k b * A * G ∧
    μ (blanketSet π b) = k b * A * C := by
  have h := slice_mass x k f g π u v hb hi he b
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [slice, atomSet, and_left_comm] using h {i} {e}
  · simpa [slice, internalBlanketSet, and_comm, selected] using h {i} Set.univ
  · simpa [slice, blanketExternalSet, selected] using h Set.univ {e}
  · simpa [slice, blanketSet, selected] using h Set.univ Set.univ

include hb hi he in
theorem rectangle (b : B) (S : Set I) (T : Set E) :
    let μ := ensemble x k f g
    μ (slice π b S T) * μ (blanketSet π b) =
      μ (slice π b S Set.univ) * μ (slice π b Set.univ T) := by
  have h : blanketSet π b = slice π b Set.univ Set.univ := by
    ext ω
    simp [blanketSet, slice]
  dsimp only
  rw [h]
  simp only [slice_mass x k f g π u v hb hi he]
  ac_rfl

include hb hi he in
theorem of_factors (P : ProbabilityMeasure Ω)
    (hm : (P : Measure Ω) = ensemble x k f g) : CondIndepGivenBlanket P π := by
  intro i b e
  rw [hm]
  simpa [slice, atomSet, internalBlanketSet, blanketExternalSet,
    and_left_comm, and_assoc, and_comm] using
      rectangle x k f g π u v hb hi he b {i} {e}

omit [Fintype B] [MeasurableSingletonClass Ω] in
theorem null_fiber (P : ProbabilityMeasure Ω) (π : BlanketProjection Ω I B E)
    (b : B) (h : (P : Measure Ω) (blanketSet π b) = 0) (i : I) (e : E) :
    (P : Measure Ω) (atomSet π i b e) = 0 ∧
    (P : Measure Ω) (internalBlanketSet π i b) = 0 ∧
    (P : Measure Ω) (blanketExternalSet π b e) = 0 :=
  ⟨measure_mono_null (fun _ hω => hω.2.1) h,
    measure_mono_null (fun _ hω => hω.2) h,
    measure_mono_null (fun _ hω => hω.1) h⟩

end

end RecognitionPhysics.Derivation.Information.BoundaryFactors
