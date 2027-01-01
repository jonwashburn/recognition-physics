import RecognitionPhysics.Derivation.Exchange.EventEvolution
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Data.Complex.Basic

/-!
# Unitary evolution from local histories

Give each participant one complex amplitude. Each ordered event carries
a unitary transformation of the two incident coordinates. This is a
direct sum of amplitude spaces, with no tensor factor at each site.
-/

namespace RecognitionPhysics.Derivation.Exchange.UnitaryEvents

open Matrix RecognitionPhysics.Exchange.Histories EventEvolution
noncomputable section

abbrev Two := Fin 2
abbrev Gate := unitaryGroup Two ℂ

def step (M : Matrix Two Two ℂ) (z : ℂ × ℂ) : ℂ × ℂ :=
  let v := M *ᵥ ![z.1, z.2]
  (v 0, v 1)

theorem vector_step (M : Matrix Two Two ℂ) (z : ℂ × ℂ) :
    ![(step M z).1, (step M z).2] = M *ᵥ ![z.1, z.2] := by
  funext i
  fin_cases i <;> rfl

theorem step_inverse (U : Gate) : Function.LeftInverse (step U.valᴴ) (step U.val) := by
  intro z
  have h : U.valᴴ * U.val = 1 := U.property.1
  unfold step
  change ((U.valᴴ *ᵥ ![(step U.val z).1, (step U.val z).2]) 0,
          (U.valᴴ *ᵥ ![(step U.val z).1, (step U.val z).2]) 1) = z
  rw [vector_step, mulVec_mulVec, h, one_mulVec]
  rfl

/-- Local preservation holds for the complex inner product, including phase. -/
theorem overlap_step (U : Gate) (x y : ℂ × ℂ) :
    star (step U.val x).1 * (step U.val y).1 + star (step U.val x).2 * (step U.val y).2 =
      star x.1 * y.1 + star x.2 * y.2 := by
  have h : U.valᴴ * U.val = 1 := U.property.1
  have ov (a b : ℂ × ℂ) :
      star a.1 * b.1 + star a.2 * b.2 = star ![a.1, a.2] ⬝ᵥ ![b.1, b.2] := by
    rw [dotProduct, Fin.sum_univ_two]
    rfl
  rw [ov, ov x y, vector_step, vector_step, star_mulVec, ← dotProduct_mulVec,
    mulVec_mulVec, h, one_mulVec]

variable {α β : Type*} [DecidableEq α] (U : Event α β → Gate)

def act (e : Event α β) := update e (step (U e).val)
def undo (e : Event α β) := update e (step (U e).valᴴ)

theorem same_output {h k : List (Event α β)}
    (hl : ∀ a, localHistory a h = localHistory a k) (x : α → ℂ) :
    evolve (act U) h x = evolve (act U) k x :=
  invariant (updates_independent (fun e => step (U e).val))
    ((swapEquiv_iff_localHistory_eq _ _).mpr hl) x

theorem adjoint_reverse (h : List (Event α β)) :
    Function.LeftInverse (evolve (undo U) h.reverse) (evolve (act U) h) :=
  reversible (fun e => undo_update e (step_inverse (U e))) h

variable [Fintype α]

theorem sum_split (e : Event α β) (v : α → ℂ) :
    (∑ a, v a) = v e.src + v e.dst +
      ∑ a ∈ (Finset.univ.erase e.src).erase e.dst, v a := by
  rw [← Finset.add_sum_erase Finset.univ v (Finset.mem_univ e.src),
    ← Finset.add_sum_erase _ v (Finset.mem_erase.mpr ⟨e.distinct.symm, Finset.mem_univ _⟩),
    add_assoc]

theorem overlap_act (e : Event α β) (x y : α → ℂ) :
    (∑ a, star (act U e x a) * act U e y a) = ∑ a, star (x a) * y a := by
  rw [sum_split e, sum_split e (fun a => star (x a) * y a)]
  apply congrArg₂ (· + ·)
  · simpa [act, update, e.distinct.symm] using
      overlap_step (U e) (x e.src, x e.dst) (y e.src, y e.dst)
  · apply Finset.sum_congr rfl
    intro i hi
    obtain ⟨hd, h⟩ := Finset.mem_erase.mp hi
    simp [act, update, hd, (Finset.mem_erase.mp h).1]

theorem overlap_history (h : List (Event α β)) (x y : α → ℂ) :
    (∑ a, star (evolve (act U) h x a) * evolve (act U) h y a) =
    ∑ a, star (x a) * y a := by
  induction h generalizing x y with
  | nil => rfl
  | cons e h ih => rw [evolve, evolve, ih, overlap_act]

theorem total_weight (h : List (Event α β)) (x : α → ℂ) :
    (∑ a, Complex.normSq (evolve (act U) h x a)) = ∑ a, Complex.normSq (x a) := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.normSq_eq_conj_mul_self]
  exact overlap_history U h x x

end
end RecognitionPhysics.Derivation.Exchange.UnitaryEvents
