import Mathlib
import RecognitionPhysics.Derivation.Quantum.CHSH.Rotation

namespace RecognitionPhysics.Derivation
namespace Quantum
namespace CHSH

open scoped BigOperators

variable {α : Type*} [Fintype α] [DecidableEq α]

def pairing (P Q : α → α → ℝ) : ℝ := ∑ p : α, ∑ q : α, P p q * Q p q

omit [DecidableEq α] in
lemma pairing_comm (P Q : α → α → ℝ) : pairing P Q = pairing Q P :=
  Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => mul_comm _ _))

lemma pairing_self (P : α → α → ℝ)
    (hsym : ∀ p q, P p q = P q p)
    (hinv : ∀ p r, (∑ q : α, P p q * P q r) = if p = r then 1 else 0) :
    pairing P P = (Fintype.card α : ℝ) := by
  have hrow : ∀ p : α, (∑ q : α, P p q * P p q) = 1 := by
    intro p
    have hd : (∑ q : α, P p q * P p q) = ∑ q : α, P p q * P q p :=
      Finset.sum_congr rfl (fun q _ => by rw [hsym p q])
    rw [hd, hinv p p, if_pos rfl]
  unfold pairing
  rw [Finset.sum_congr rfl (fun p _ => hrow p)]
  simp

omit [DecidableEq α] in

lemma pairing_anticomm (P Q : α → α → ℝ)
    (hQsym : ∀ p q, Q p q = Q q p)
    (hanti : ∀ p r, (∑ q : α, P p q * Q q r) + (∑ q : α, Q p q * P q r) = 0) :
    pairing P Q = 0 := by
  have hPQ : pairing P Q = ∑ p : α, ∑ q : α, P p q * Q q p :=
    Finset.sum_congr rfl (fun p _ =>
      Finset.sum_congr rfl (fun q _ => by rw [hQsym p q]))
  have hswap : (∑ p : α, ∑ q : α, Q p q * P q p)
      = ∑ p : α, ∑ q : α, P p q * Q q p := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ => mul_comm _ _))
  have hzero : (∑ p : α, ((∑ q : α, P p q * Q q p) + (∑ q : α, Q p q * P q p)))
      = 0 := by
    rw [Finset.sum_congr rfl (fun p _ => hanti p p)]
    simp
  rw [Finset.sum_add_distrib, hswap] at hzero
  rw [hPQ]
  linarith

omit [DecidableEq α] in

lemma pairing_rot (P M N : α → α → ℝ) (c s : ℝ) :
    pairing P (fun p q => c * M p q + s * N p q)
      = c * pairing P M + s * pairing P N := by
  unfold pairing
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun q _ => by ring)

theorem symm_invol_rotate_gen (M N : α → α → ℝ)
    (hanti : ∀ p r, (∑ q : α, M p q * N q r) + (∑ q : α, N p q * M q r) = 0)
    (hNinv : ∀ p r, (∑ q : α, N p q * N q r) = if p = r then 1 else 0)
    (hMinv : ∀ p r, (∑ q : α, M p q * M q r) = if p = r then 1 else 0)
    (hNsym : ∀ p q, N p q = N q p)
    (hMsym : ∀ p q, M p q = M q p)
    {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    (∀ p q, (c * M p q + s * N p q) = (c * M q p + s * N q p))
    ∧ (∀ p r, (∑ q : α, (c * M p q + s * N p q) * (c * M q r + s * N q r))
        = if p = r then 1 else 0) := by
  set e := Fintype.equivFin α with he
  set M' : Fin (Fintype.card α) → Fin (Fintype.card α) → ℝ :=
    fun i j => M (e.symm i) (e.symm j) with hM'
  set N' : Fin (Fintype.card α) → Fin (Fintype.card α) → ℝ :=
    fun i j => N (e.symm i) (e.symm j) with hN'
  have hMsym' : ∀ i j, M' i j = M' j i := by
    intro i j
    simp only [hM']
    exact hMsym _ _
  have hNsym' : ∀ i j, N' i j = N' j i := by
    intro i j
    simp only [hN']
    exact hNsym _ _
  have hMinv' : ∀ i k, (∑ a : Fin (Fintype.card α), M' i a * M' a k)
      = if i = k then 1 else 0 := by
    intro i k
    rw [← Equiv.sum_comp e (fun a => M' i a * M' a k)]
    simp only [hM', Equiv.symm_apply_apply]
    rw [hMinv]
    simp only [Equiv.apply_eq_iff_eq]
  have hNinv' : ∀ i k, (∑ a : Fin (Fintype.card α), N' i a * N' a k)
      = if i = k then 1 else 0 := by
    intro i k
    rw [← Equiv.sum_comp e (fun a => N' i a * N' a k)]
    simp only [hN', Equiv.symm_apply_apply]
    rw [hNinv]
    simp only [Equiv.apply_eq_iff_eq]
  have hanti' : ∀ i k, (∑ a : Fin (Fintype.card α), M' i a * N' a k)
      + (∑ a : Fin (Fintype.card α), N' i a * M' a k) = 0 := by
    intro i k
    rw [← Equiv.sum_comp e (fun a => M' i a * N' a k),
      ← Equiv.sum_comp e (fun a => N' i a * M' a k)]
    simp only [hM', hN', Equiv.symm_apply_apply]
    exact hanti _ _
  obtain ⟨hsym', hinv'⟩ :=
    symm_invol_rotate M' N' hanti' hNinv' hMinv' hNsym' hMsym' hcs
  refine ⟨fun p q => ?_, fun p r => ?_⟩
  · have h1 := hsym' (e p) (e q)
    simp only [hM', hN', Equiv.symm_apply_apply] at h1
    exact h1
  · have h2 := hinv' (e p) (e r)
    rw [← Equiv.sum_comp e
      (fun a => (c * M' (e p) a + s * N' (e p) a)
        * (c * M' a (e r) + s * N' a (e r)))] at h2
    simp only [hM', hN', Equiv.symm_apply_apply, Equiv.apply_eq_iff_eq] at h2
    exact h2

end CHSH
end Quantum
end RecognitionPhysics.Derivation
