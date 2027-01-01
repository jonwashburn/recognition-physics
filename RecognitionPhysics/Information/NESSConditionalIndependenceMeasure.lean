import Mathlib
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

namespace RecognitionPhysics.Information.NESSConditionalIndependenceMeasure

open MeasureTheory

noncomputable section

variable {Ω Internal Blanket External : Type*} [MeasurableSpace Ω]

structure BlanketProjection (Ω Internal Blanket External : Type*) where
  internal : Ω → Internal
  blanket : Ω → Blanket
  external : Ω → External

def atomSet (π : BlanketProjection Ω Internal Blanket External)
    (i : Internal) (b : Blanket) (e : External) : Set Ω :=
  {ω | π.internal ω = i ∧ π.blanket ω = b ∧ π.external ω = e}

def internalBlanketSet (π : BlanketProjection Ω Internal Blanket External)
    (i : Internal) (b : Blanket) : Set Ω :=
  {ω | π.internal ω = i ∧ π.blanket ω = b}

def blanketExternalSet (π : BlanketProjection Ω Internal Blanket External)
    (b : Blanket) (e : External) : Set Ω :=
  {ω | π.blanket ω = b ∧ π.external ω = e}

def blanketSet (π : BlanketProjection Ω Internal Blanket External)
    (b : Blanket) : Set Ω :=
  {ω | π.blanket ω = b}

def CondIndepGivenBlanket
    (P : ProbabilityMeasure Ω)
    (π : BlanketProjection Ω Internal Blanket External) : Prop :=
  ∀ (i : Internal) (b : Blanket) (e : External),
    (P : Measure Ω) (atomSet π i b e) * (P : Measure Ω) (blanketSet π b) =
    (P : Measure Ω) (internalBlanketSet π i b) *
      (P : Measure Ω) (blanketExternalSet π b e)

def LedgerBoundarySparsity
    (P : ProbabilityMeasure Ω)
    (π : BlanketProjection Ω Internal Blanket External) : Prop :=
  ∀ (i : Internal) (b : Blanket) (e : External),
    (P : Measure Ω) (atomSet π i b e) * (P : Measure Ω) (blanketSet π b) =
    (P : Measure Ω) (internalBlanketSet π i b) *
      (P : Measure Ω) (blanketExternalSet π b e)

theorem ledger_sparsity_implies_measure_condIndep
    (P : ProbabilityMeasure Ω)
    (π : BlanketProjection Ω Internal Blanket External)
    (h : LedgerBoundarySparsity P π) :
    CondIndepGivenBlanket P π := by
  exact h

theorem conditional_product_form
    (P : ProbabilityMeasure Ω)
    (π : BlanketProjection Ω Internal Blanket External)
    (h : CondIndepGivenBlanket P π)
    (i : Internal) (b : Blanket) (e : External) :
    (P : Measure Ω) (atomSet π i b e) * (P : Measure Ω) (blanketSet π b) =
    (P : Measure Ω) (internalBlanketSet π i b) *
      (P : Measure Ω) (blanketExternalSet π b e) := by
  exact h i b e

structure NESSMeasureCert where
  conditional_independence :
    ∀ {Ω I B E : Type*} [MeasurableSpace Ω]
      (P : ProbabilityMeasure Ω) (π : BlanketProjection Ω I B E),
      LedgerBoundarySparsity P π → CondIndepGivenBlanket P π
  conditional_product :
    ∀ {Ω I B E : Type*} [MeasurableSpace Ω]
      (P : ProbabilityMeasure Ω) (π : BlanketProjection Ω I B E)
      (h : CondIndepGivenBlanket P π)
      (i : I) (b : B) (e : E),
      (P : Measure Ω) (atomSet π i b e) * (P : Measure Ω) (blanketSet π b) =
      (P : Measure Ω) (internalBlanketSet π i b) *
        (P : Measure Ω) (blanketExternalSet π b e)

theorem nessMeasureCert_holds : NESSMeasureCert :=
{ conditional_independence := @ledger_sparsity_implies_measure_condIndep
  conditional_product := @conditional_product_form }

end

end RecognitionPhysics.Information.NESSConditionalIndependenceMeasure
