import RecognitionPhysics.Derivation.Exchange.FiniteObservation
import RecognitionPhysics.Derivation.Exchange.UnitaryEvents

/-!
# Orthogonal outputs distinguish the history classes

Each permutation acts on basis vectors of a complex space. For two
histories that disagree at a participant we choose a finite space and
a family of such unitary actions. The actions of disjoint events
commute. On a common unit vector the two histories have orthogonal
outputs. The choice of actions may depend on the pair of histories.
-/

namespace RecognitionPhysics.Derivation.Exchange.OrthogonalObservation

open RecognitionPhysics.Exchange.Histories Matrix EventEvolution FiniteObservation

noncomputable section

variable {X : Type*} [DecidableEq X] [Fintype X]

def liftPerm (P : Equiv.Perm X) : Matrix X X ℂ :=
  Matrix.of fun i j => if i = P j then 1 else 0

theorem unitary (P : Equiv.Perm X) : liftPerm P ∈ unitaryGroup X ℂ := by
  rw [mem_unitaryGroup_iff']
  ext i j : 1
  simp [mul_apply, Matrix.star_apply, liftPerm, Matrix.one_apply]
  by_cases h : i = j
  · simp [h]
  · simp [h, Ne.symm h]

def basis (i : X) : X → ℂ := Pi.single i 1

theorem on_basis (P : Equiv.Perm X) (i : X) : liftPerm P *ᵥ basis i = basis (P i) := by
  funext j
  simp [basis, mulVec, dotProduct, Pi.single_apply, mul_ite, liftPerm]

theorem compose (P Q : Equiv.Perm X) :
    liftPerm P * liftPerm Q = liftPerm (Q.trans P) := by
  ext i j : 1
  simp [liftPerm, mul_apply, mul_ite]

theorem overlap (i j : X) :
    star (basis i) ⬝ᵥ basis j = if i = j then 1 else 0 := by
  simp [basis, dotProduct, Pi.single_apply]
  by_cases h : i = j
  · simp [h]
  · simp [h, Ne.symm h]

variable {α β : Type*}

def run (P : Event α β → Matrix X X ℂ) (e : Event α β) (v : X → ℂ) : X → ℂ :=
  P e *ᵥ v

theorem preserve_commutation {P : Event α β → Equiv.Perm X}
    (hi : Independent (fun e => P e)) : Independent (run (fun e => liftPerm (P e))) := by
  intro e f hd v
  have heq : (P f).trans (P e) = (P e).trans (P f) := Equiv.ext (hi e f hd)
  simp only [run, mulVec_mulVec, compose, heq]

theorem basis_output (P : Event α β → Equiv.Perm X) (h : List (Event α β)) (i : X) :
    evolve (run (fun e => liftPerm (P e))) h (basis i) =
      basis (evolve (fun e => P e) h i) := by
  induction h generalizing i with
  | nil => rfl
  | cons e h ih =>
    rw [evolve, evolve]
    change evolve _ _ (liftPerm (P e) *ᵥ basis i) = _
    rw [on_basis, ih]

def OrthogonalWitness (h k : List (Event α β)) (m : ℕ) : Prop :=
  ∃ P : Event α β → Matrix (Fin (m+1)) (Fin (m+1)) ℂ,
    (∀ e, P e ∈ unitaryGroup (Fin (m+1)) ℂ) ∧ Independent (run P) ∧
    ∃ v : Fin (m+1) → ℂ,
      star v ⬝ᵥ v = 1 ∧
      star (evolve (run P) h v) ⬝ᵥ evolve (run P) h v = 1 ∧
      star (evolve (run P) k v) ⬝ᵥ evolve (run P) k v = 1 ∧
      star (evolve (run P) h v) ⬝ᵥ evolve (run P) k v = 0

theorem orthogonal_iff [DecidableEq α] (h k : List (Event α β)) :
    (∃ m ≤ max h.length k.length, OrthogonalWitness h k m) ↔ ¬ SwapEquiv h k := by
  constructor
  · rintro ⟨m, _, P, _, hi, v, _, h1, _, h0⟩ hk
    rw [← invariant hi hk v, h1] at h0
    exact one_ne_zero h0
  · intro hn
    obtain ⟨m, hm, a, P, hp⟩ := (separates_iff h k).mpr hn
    refine ⟨m, hm, fun e => liftPerm (observe a P e), fun e => unitary _,
      preserve_commutation (acts_independently a P), basis 0, ?_⟩
    simp [basis_output, overlap, hp]

end
end RecognitionPhysics.Derivation.Exchange.OrthogonalObservation
