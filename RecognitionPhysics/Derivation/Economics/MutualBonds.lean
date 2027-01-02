import RecognitionPhysics.Ethics.Effects

/-!
# Why two people need more than their mutual bonds

In a two-vertex chart, every bond has both people as endpoints. Both see
the entire cost. Any action therefore gives the same signed harm to both
people. This limitation concerns incident cost, not directed net flow.
-/

namespace RecognitionPhysics.Derivation.Economics.MutualBonds

open RecognitionPhysics.Ethics
open BondConservation Effects Harm

variable {k E : ℕ} {X : Type*}

theorem both (x y i : Fin 2) (h : x ≠ y) : x.val = i.val ∨ y.val = i.val := by
  have : x.val ≠ y.val := fun he => h (Fin.ext he)
  omega

theorem all_incident (C : Chart 2 k E) (f : X → Fin E → ℝ) (s : X) (i : Fin 2) :
    (reading C f s).incidentBonds i.val = bondIds E := by
  change (bondIds E).filter _ = _
  apply Finset.filter_true_of_mem
  intro b hb
  have hl := mem_bondIds_iff.mp hb
  simpa only [reading, ofFlow, dif_pos hl] using
    both (C.src ⟨b,hl⟩) (C.dst ⟨b,hl⟩) i (C.src_ne_dst _)

theorem cost_eq (C : Chart 2 k E) (f : X → Fin E → ℝ) (s : X) (i j : Fin 2) :
    (reading C f s).agentCost i.val = (reading C f s).agentCost j.val := by
  simp only [BondLedger.agentCost, all_incident]

theorem harm_eq (C : Chart 2 k E) (f : X → Fin E → ℝ) (s t : X)
    (actor i j : Fin 2) :
    harm actor.val i.val (effect f actor s t) (reading C f s) rfl =
      harm actor.val j.val (effect f actor s t) (reading C f s) rfl := by
  rw [effect_harm,effect_harm,cost_eq C f t i j,cost_eq C f s i j]

end RecognitionPhysics.Derivation.Economics.MutualBonds
