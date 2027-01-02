import RecognitionPhysics.Derivation.Exchange.LocalCapacity
import RecognitionPhysics.Derivation.Exchange.OrthogonalObservation

/-!
# One unitary observation for all histories within the bound

Use a basis vector for each tuple of registers. An event acts on the
whole space by a permutation matrix. The initial state and every
event matrix are fixed before either history is supplied.
-/

namespace RecognitionPhysics.Derivation.Exchange.UniformUnitary

open Matrix RecognitionPhysics.Exchange.Histories
open EventEvolution WordRegister UniformObservation OrthogonalObservation

variable {α β X Y : Type*}

def transport (f : X ≃ Y) (P : Event α β → Equiv.Perm X)
    (e : Event α β) : Equiv.Perm Y :=
  (f.symm.trans (P e)).trans f

theorem transport_at (f : X ≃ Y) (P : Event α β → Equiv.Perm X)
    (e : Event α β) (x : X) : transport f P e (f x) = f (P e x) := by
  simp [transport]

theorem transport_commutes (f : X ≃ Y) (P : Event α β → Equiv.Perm X)
    (hi : Independent (fun e => P e)) : Independent (fun e => transport f P e) := by
  intro e g hd y
  obtain ⟨x,rfl⟩ := f.surjective y
  simp only [transport_at, hi e g hd x]

theorem transport_history (f : X ≃ Y) (P : Event α β → Equiv.Perm X)
    (h : List (Event α β)) (x : X) :
    evolve (fun e => transport f P e) h (f x) = f (evolve (fun e => P e) h x) := by
  induction h generalizing x with
  | nil => rfl
  | cons e h ih => rw [evolve, transport_at, evolve, ih]

/-- A common choice of matrices and unit input. -/
def HasObserver (α β : Type*) [DecidableEq α] (n d : ℕ) : Prop :=
  ∃ (P : Event α β → Matrix (Fin d) (Fin d) ℂ) (v : Fin d → ℂ),
    (∀ e, P e ∈ unitaryGroup (Fin d) ℂ) ∧ Independent (run P) ∧
    star v ⬝ᵥ v = 1 ∧
    (∀ h, star (evolve (run P) h v) ⬝ᵥ evolve (run P) h v = 1) ∧
    ∀ h k, Bounded n h → Bounded n k →
      (star (evolve (run P) h v) ⬝ᵥ evolve (run P) k v = 0 ↔ ¬ SwapEquiv h k)

variable [DecidableEq α]

theorem of_permutations (n d : ℕ) (f : X ≃ Fin d)
    (P : Event α β → Equiv.Perm X) (x : X)
    (hi : Independent (fun e => P e))
    (he : ∀ h k, Bounded n h → Bounded n k →
      (evolve (fun e => P e) h x = evolve (fun e => P e) k x ↔ SwapEquiv h k)) :
    HasObserver α β n d := by
  refine ⟨fun e => liftPerm (transport f P e), basis (f x),
    fun e => OrthogonalObservation.unitary _,
    preserve_commutation (transport_commutes _ _ hi), ?_, ?_, ?_⟩
  · simp [overlap]
  · intro h
    simp [basis_output, overlap]
  · intro h k hh hk
    rw [basis_output, basis_output, overlap, transport_history, transport_history]
    simp [he h k hh hk]

theorem single_observer (α β : Type*) [DecidableEq α] [Finite α] [Finite β] (n : ℕ) :
    HasObserver α β n
      (capacity (2 * ((Nat.card α - 1) * Nat.card β)) n ^ Nat.card α) := by
  letI : Finite (State α β n) := finite_state n
  letI := Fintype.ofFinite (State α β n)
  have eq := LocalCapacity.state_card (α := α) (β := β) n
  rw [Nat.card_eq_fintype_card] at eq
  exact of_permutations n _ (Fintype.equivFinOfCardEq eq) (action n) (start α β n)
    (commuting n) (fun _ _ hh hk => distinguish hh hk)

end RecognitionPhysics.Derivation.Exchange.UniformUnitary
