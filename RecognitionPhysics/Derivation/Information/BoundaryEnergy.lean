import RecognitionPhysics.Derivation.Information.BoundaryFactors

namespace RecognitionPhysics.Derivation.Information.BoundaryEnergy

open MeasureTheory
open scoped ENNReal
open RecognitionPhysics.Information.NESSConditionalIndependenceMeasure

noncomputable section

open RecognitionPhysics.Derivation.Information.BoundaryFactors

variable {Ω I B E L R : Type*} [MeasurableSpace Ω]

def side (β : ℝ) (U : B → L → ℝ) (b : B) (l : L) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-β * U b l))

theorem side_sum_pos [Fintype L] [Nonempty L] (β : ℝ) (U : B → L → ℝ) (b : B) :
    0 < ∑ l, side β U b l := by
  obtain ⟨a⟩ := ‹Nonempty L›
  exact lt_of_lt_of_le (show 0 < side β U b a from
    ENNReal.ofReal_pos.mpr (Real.exp_pos _))
    (Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ a))

variable [Fintype B] [Fintype L] [Fintype R]
  (x : B → L → R → Ω) (k : B → ℝ≥0∞) (β : ℝ) (U : B → L → ℝ) (V : B → R → ℝ)

/-- The potential is a sum of terms with only the boundary in common. -/
def energyMeasure : Measure Ω :=
  ∑ b, ∑ l, ∑ r, (k b * ENNReal.ofReal (Real.exp (-β * (U b l + V b r)))) •
    Measure.dirac (x b l r)

def partition : ℝ≥0∞ :=
  ∑ b, k b * (∑ l, side β U b l) * ∑ r, side β V b r

theorem split :
    energyMeasure x k β U V = ensemble x k (side β U) (side β V) := by
  simp only [energyMeasure, ensemble, side, mul_add, Real.exp_add,
    ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc]

theorem total : energyMeasure x k β U V Set.univ = partition k β U V := by
  rw [split, total_mass]
  rfl

theorem admissible [Nonempty L] [Nonempty R]
    (hk : ∀ b, k b ≠ ⊤) (hp : ∃ b, k b ≠ 0) :
    partition k β U V ≠ 0 ∧ partition k β U V ≠ ⊤ := by
  unfold partition
  constructor
  · obtain ⟨b, hb⟩ := hp
    exact ne_of_gt (lt_of_lt_of_le
      (pos_iff_ne_zero.mpr (mul_ne_zero (mul_ne_zero hb (ne_of_gt (side_sum_pos β U b)))
        (ne_of_gt (side_sum_pos β V b))))
      (Finset.single_le_sum (fun a _ =>
        (bot_le : 0 ≤ k a * (∑ l, side β U a l) * ∑ r, side β V a r)) (Finset.mem_univ b)))
  · apply ENNReal.sum_ne_top.mpr
    exact fun b _ => ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (hk b) (ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.ofReal_ne_top))
      (ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.ofReal_ne_top)

variable (h0 : partition k β U V ≠ 0) (hf : partition k β U V ≠ ⊤)

def law (h0 : partition k β U V ≠ 0) (hf : partition k β U V ≠ ⊤) :
    ProbabilityMeasure Ω :=
  ⟨(partition k β U V)⁻¹ • energyMeasure x k β U V,
    ⟨by rw [Measure.smul_apply, smul_eq_mul, total, ENNReal.inv_mul_cancel h0 hf]⟩⟩

theorem law_conditional [MeasurableSingletonClass Ω]
    (π : BlanketProjection Ω I B E) (u : B → L → I) (v : B → R → E)
    (hb : ∀ b l r, π.blanket (x b l r) = b)
    (hi : ∀ b l r, π.internal (x b l r) = u b l)
    (he : ∀ b l r, π.external (x b l r) = v b r) :
    CondIndepGivenBlanket (law x k β U V h0 hf) π := by
  apply of_factors x (fun b => (partition k β U V)⁻¹ * k b)
    (side β U) (side β V) π u v hb hi he
  change (partition k β U V)⁻¹ • energyMeasure x k β U V = _
  rw [split]
  simp only [ensemble, Finset.smul_sum, smul_smul, mul_assoc]

end

end RecognitionPhysics.Derivation.Information.BoundaryEnergy
