import RecognitionPhysics.Derivation.Quantum.QubitVertices

namespace RecognitionPhysics.Derivation.Quantum.QubitPointwise.Flagged

open RecognitionPhysics.Consciousness.KrausScalarGramRecovery
open RecognitionPhysics.Consciousness.FiniteDecisionRecovery
open RecognitionPhysics.Consciousness.FiniteRecoveryChannel
open RecognitionPhysics.Consciousness.SharpDecisionRecovery
open RecognitionPhysics.Consciousness.CalibratedDecisionRecovery
open RecognitionPhysics.Consciousness.SupremumDecisionRecovery
open RecognitionPhysics.Consciousness.FiniteDecisionRecoveryExamples
open SharpCriterion SharpRate QubitConstant Matrix
open scoped Kronecker ComplexOrder MatrixOrder

noncomputable section

/-- A flagged-channel analogue of the public `Budget`. -/
def FamilyBudget (D t : ℝ) : Prop :=
  ∀ {F : Type} [Fintype F] [DecidableEq F] (M : Mixture F),
    ∃ (B : Type) (_ : Fintype B) (_ : DecidableEq B) (R : B → Matrix (Fin 2) (F × Fin 2) ℂ),
      KrausTracePreserving R ∧
      ∀ (available : Bool → Set (Out F)) (a c s : Bool → ℝ),
        ScoreData M.K qubitTests available a c s →
        (∑ j, (1 - s j / |c j|)) = D → Recovers M.K R t

def FamilyFull (D t : ℝ) : Prop :=
  ∀ {F : Type} [Fintype F] [DecidableEq F] (M : Mixture F),
    ∃ (B : Type) (_ : Fintype B) (_ : DecidableEq B) (R : B → Matrix (Fin 2) (F × Fin 2) ℂ),
      KrausTracePreserving R ∧
      ∀ (a c s : Bool → ℝ),
        ScoreData M.K qubitTests (fun _ => Set.univ) a c s →
        (∑ j, (1 - s j / |c j|)) = D → Recovers M.K R t

theorem family_upper (D : ℝ) : FamilyBudget D (polygon |1-D|) := by
  intro F _ _ M
  refine ⟨F,inferInstance,inferInstance,M.R,M.decode_tp,?_⟩
  intro available a c s h hs
  rw [← hs]
  exact M.uniform h

/-- Sharp for every attainable deficit in the flagged orthogonal family.
The single decoder reads only the label and undoes the most likely unitary. -/
theorem family_exact {D : ℝ} (hd : |1-D| ≤ 1) :
    IsLeast {t | FamilyBudget D t} (polygon |1-D|) := by
  refine ⟨family_upper D,?_⟩
  intro t ht
  obtain ⟨w,hq,he⟩ := mass_exists (abs_nonneg (1-D)) hd
  obtain ⟨B,fb,db,R,_,hr⟩ := ht w.model
  obtain ⟨A,s,hs,hd'⟩ := w.realizes.restricted (hq.symm.trans w.model_q.symm)
  rw [← he,← w.model_error]
  exact w.model.floor (hr A _ _ _ hs hd')

theorem family_full_exact {D : ℝ} (hl : 0 ≤ D) (hu : D ≤ 1) :
    IsLeast {t | FamilyFull D t} (polygon (1-D)) := by
  constructor
  · intro F _ _ M
    obtain ⟨B,fb,db,R,hR,hr⟩ := family_upper D M
    rw [abs_of_nonneg (sub_nonneg.mpr hu)] at hr
    exact ⟨B,fb,db,R,hR,hr _⟩
  · intro t ht
    obtain ⟨w,hq,he⟩ := mass_exists (sub_nonneg.mpr hu) (sub_le_self 1 hl)
    obtain ⟨B,fb,db,R,_,hr⟩ := ht w.model
    rw [← he,← w.model_error]
    exact w.model.floor (hr _ _ _ w.realizes.full
      (by rw [w.realizes.deficit,w.model_q,hq]; ring))

theorem polygon_lower {D : ℝ} (hd : |1-D| ≤ 1) : polygon |1-D| ≤ optimum D := by
  refine le_csInf ⟨curve D, @pointwise_upper D⟩ ?_
  intro t ht
  apply (family_exact hd).2
  intro F _ _ M
  exact ht M.K M.tp

theorem polygon_full_lower {D : ℝ} (hl : 0 ≤ D) (hu : D ≤ 1) :
    polygon (1-D) ≤ fullOptimum D := by
  have h : FullBudget D (curve D) := budget_full (pointwise_upper D)
  refine le_csInf ⟨curve D,@h⟩ ?_
  intro t ht
  apply (family_full_exact hl hu).2
  intro F _ _ M
  exact ht M.K M.tp

/-- Unrestricted channels retain the published upper bound and inherit
both independent lower bounds. -/
theorem improved {D : ℝ} (hl : 0 ≤ D) (hu : D ≤ 1) :
    max (envelope D) (polygon (1-D)) ≤ fullOptimum D ∧
      fullOptimum D ≤ optimum D ∧ optimum D ≤ curve D := by
  obtain ⟨he,h⟩ := full_optimum_bounds hl hu
  exact ⟨max_le he (polygon_full_lower hl hu),h⟩

theorem improved_restricted {D : ℝ} (hd : |1-D| ≤ 1) :
    max (envelope D) (polygon |1-D|) ≤ optimum D ∧ optimum D ≤ curve D := by
  obtain ⟨he,h⟩ := optimum_bounds hd
  exact ⟨max_le he (polygon_lower hd),h⟩


end
end RecognitionPhysics.Derivation.Quantum.QubitPointwise.Flagged
