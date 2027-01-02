import RecognitionPhysics.Derivation.Economics.OpportunityLedger

/-!
# Resources that no feasible action list can distinguish

The six readings determine how much effort is usable for production.
When past consumption is zero, they determine total material up to an
arbitrary even surplus. The effort budget has an independent arbitrary
surplus. The construction puts inaccessible raw units at one person and
excess effort at the other. Neither is transferable in this model.
-/

namespace RecognitionPhysics.Derivation.Economics.UnusableResources

open RecognitionPhysics.Economics.Foundation.ResourceDynamics
open ResourceTests ResourceOrder SharedResource SixReadings OpportunityLedger

def pairs (s : PhysicalState) : ℕ :=
  min s.alice.raw s.alice.effort + min s.bob.raw s.bob.effort

def zeroCounters (s : PhysicalState) : Prop :=
  spentUnits s = 0 ∧ s.alice.spent + s.bob.spent = 0

def excess (s : PhysicalState) (m n : ℕ) : PhysicalState where
  alice := ⟨min s.alice.raw s.alice.effort + m, s.alice.ready, s.alice.stored, 0,
    min s.alice.raw s.alice.effort, 0⟩
  bob := ⟨min s.bob.raw s.bob.effort, s.bob.ready, s.bob.stored, 0,
    min s.bob.raw s.bob.effort + n, 0⟩

variable (c : Standard) {s t : PhysicalState} {m n : ℕ}

theorem unchanged (s : PhysicalState) (m n : ℕ) :
    book c (excess s m n) = book c s := by
  rw [equality,comparison]
  simp [Agree,same_iff,excess]

theorem data (s : PhysicalState) (m n : ℕ) :
    zeroCounters (excess s m n) ∧
    (excess s m n).material = budget s + 2 * m ∧
    (excess s m n).effortBudget = pairs s + n := by
  simp [zeroCounters,spentUnits,PhysicalState.material,Stock.material,
    PhysicalState.effortBudget,Stock.effortBudget,budget,usable,excess,pairs]
  omega

theorem least (h : book c s = book c t) :
    budget s ≤ t.material ∧ pairs s ≤ t.effortBudget := by
  have ha := comparison.mp ((equality c).mp h)
  have hx := same_iff.mp ha.1
  have hy := same_iff.mp ha.2
  simp only [budget,usable,PhysicalState.material,Stock.material,pairs,
    PhysicalState.effortBudget,Stock.effortBudget]
  omega

theorem exact_set :
    (∃ t, book c s = book c t ∧ zeroCounters t ∧ t.material = m ∧ t.effortBudget = n) ↔
      (∃ j, m = budget s + 2 * j) ∧ pairs s ≤ n := by
  constructor
  · rintro ⟨t,h,hf,rfl,rfl⟩
    refine ⟨⟨(t.alice.raw - t.alice.effort) + (t.bob.raw - t.bob.effort),?_⟩,
      (least c h).2⟩
    have g := (equality c).mp h
    have he := le_antisymm (monotone (fun as => (g as).mp)) (monotone (fun as => (g as).mpr))
    rw [he,material_split,hf.1]
    unfold blocked
    omega
  · rintro ⟨⟨j,rfl⟩,h⟩
    obtain ⟨h1,h2,h3⟩ := data s j (n - pairs s)
    exact ⟨_,(unchanged c s j (n - pairs s)).symm,h1,h2,by omega⟩

theorem no_material_readout :
    ¬ ∃ f : RecognitionPhysics.Ethics.BondConservation.BondLedger → ℕ, ∀ s, f (book c s) = s.material := by
  rintro ⟨f,h⟩
  have same := congrArg f ((unchanged c initial 1 0).trans (unchanged c initial 0 0).symm)
  rw [h,h,(data _ _ _).2.1,(data _ _ _).2.1] at same
  omega

end RecognitionPhysics.Derivation.Economics.UnusableResources
