import RecognitionPhysics.Derivation.Quantum.ModeCost
import RecognitionPhysics.Derivation.Quantum.Generator

/-!
# Interpolating a step under the mode cost condition

For the existing eight-mode, time-independent Hermitian interpolation,
requiring nonincrease at two incommensurate times forces a diagonal
generator. Every coordinate probability is then constant in time.
Only normalized signals with positive input and output magnitudes enter
the cost premise.
-/

namespace RecognitionPhysics.Derivation.Quantum.ModeFlow

open Matrix Generator UnitaryStep ModeCost Foundation.ComplexStructureForcing
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {A : Type} [Fintype A] {K : A → WaveMatrix} {H : WaveMatrix}
  {W : ℝ → WaveMatrix}

def mode (i : Fin 8) : WaveMatrix := diagonal (fun k => if k = i then 1 else 0)

theorem diagonal_iff {U : WaveMatrix} : U.IsDiag ↔ ∀ i, Commute U (mode i) := by
  constructor
  · intro hd i
    change U * mode i = mode i * U
    ext j k
    rw [mode,mul_diagonal,diagonal_mul]
    by_cases hjk : j = k
    · subst k
      exact mul_comm _ _
    · rw [hd hjk,zero_mul,mul_zero]
  · intro h j k hjk
    have e := congrArg (fun X : WaveMatrix => X j k) (h k).eq
    simpa [mode,mul_diagonal,diagonal_mul,hjk] using e

theorem permutation_action (h : Interpolation K H W) {t : ℝ} (hc : Nonincreasing (W t)) :
    ∃ p : Equiv.Perm (Fin 8), ∀ i, action W t (mode (p i)) = mode i := by
  have hu := h.2.2.2.2.2.1 t
  obtain ⟨p,c,_,he⟩ := phase_of_nonincreasing hu hc
  have entry (j k) : W t j k = c j * (if p j = k then 1 else 0) := by
    have e := he (Pi.single k 1) j
    simpa [mulVec_single_one,Pi.single_apply] using e
  refine ⟨p,fun i => ?_⟩
  have hp : W t * mode (p i) = mode i * W t := by
    ext j k
    rw [mode,mode,mul_diagonal,diagonal_mul,entry]
    by_cases heq : p j = k
    · subst k
      simp [mul_ite,ite_mul]
    · simp [heq]
  rw [action,hp,Matrix.mul_assoc,Matrix.mul_eq_one_comm.mp hu,mul_one]

/-- Each tested permutation disappears after a common finite number of steps. -/
theorem return_time (h : Interpolation K H W) {t : ℝ} (hc : Nonincreasing (W t))
    (i : Fin 8) : action W (Fintype.card (Equiv.Perm (Fin 8)) * t) (mode i) = mode i := by
  obtain ⟨p,hp⟩ := permutation_action h hc
  have iter (n : ℕ) : action W (n * t) (mode ((p ^ n) i)) = mode i := by
    induction n with
    | zero => simp [action_zero h]
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul,action_add h,pow_succ',Equiv.Perm.mul_apply,hp]
      exact ih
  simpa only [pow_card_eq_one,Equiv.Perm.one_apply] using iter (Fintype.card (Equiv.Perm (Fin 8)))

def fixing (h : Interpolation K H W) (i : Fin 8) : AddSubgroup ℝ where
  carrier := {t | action W t (mode i) = mode i}
  zero_mem' := action_zero h _
  add_mem' := by
    intro s t hs ht
    change action W t (mode i) = mode i at ht
    change action W (s+t) (mode i) = mode i
    rw [action_add h,ht]
    exact hs
  neg_mem' := by
    intro t ht
    change action W t (mode i) = mode i at ht
    simpa only [ht] using inverse_action h t (mode i)

theorem two_times_fix (h : Interpolation K H W) {θ : ℝ} (hi : Irrational θ)
    (h1 : Nonincreasing (W 1)) (hθ : Nonincreasing (W θ)) (t : ℝ) (i : Fin 8) :
    action W t (mode i) = mode i := by
  let n : ℝ := Fintype.card (Equiv.Perm (Fin 8))
  have hn : n ≠ 0 := by unfold n; exact_mod_cast Fintype.card_ne_zero
  have hd : Dense (AddSubgroup.closure {n * θ, n * 1} : Set ℝ) := by
    apply dense_addSubgroupClosure_pair_iff.mpr
    rw [mul_div_mul_left _ _ hn,div_one]
    exact hi
  have incl : AddSubgroup.closure {n * θ,n * 1} ≤ fixing h i := by
    rw [AddSubgroup.closure_le,Set.pair_subset_iff]
    exact ⟨return_time h hθ i,return_time h h1 i⟩
  have he : Set.EqOn (fun s => action W s (mode i)) (fun _ => mode i)
      (AddSubgroup.closure {n * θ, n * 1} : Set ℝ) := fun _ hs => incl hs
  exact he.closure (continuous_action h _) continuous_const (hd t)

theorem generator_diagonal (h : Interpolation K H W)
    (he : ∀ t i, action W t (mode i) = mode i) : H.IsDiag := by
  apply diagonal_iff.mpr
  intro i
  have hd := action_derivative h (mode i)
  rw [show (fun t => action W t (mode i)) = (fun _ => mode i) from funext fun t => he t i] at hd
  have e := hd.unique (hasDerivAt_const (0 : ℝ) (mode i))
  exact sub_eq_zero.mp ((smul_eq_zero.mp e).resolve_left Complex.I_ne_zero)

theorem constant_magnitudes (h : Interpolation K H W) (hd : H.IsDiag)
    (t : ℝ) (f : Signal8) (i : Fin 8) : ‖(W t *ᵥ f) i‖ = ‖f i‖ := by
  have ht : (W t).IsDiag := by
    apply diagonal_iff.mpr
    intro j
    rw [h.2.2.1]
    exact (((diagonal_iff.mp hd j).smul_left Complex.I).smul_left t).exp_left ℝ
  have hu := h.2.2.2.2.2.1 t
  have e : star (W t i i) * W t i i = 1 := by
    have e := congrArg (fun M : WaveMatrix => M i i) hu
    rw [← ht.diagonal_diag] at e
    simpa [diagonal_mul,diag_apply] using e
  have en := congrArg norm e
  rw [norm_mul,norm_star,norm_one] at en
  have hn : ‖W t i i‖ = 1 := by nlinarith [norm_nonneg (W t i i)]
  have he : (W t *ᵥ f) i = W t i i * f i := by
    change (∑ j, W t i j * f j) = _
    apply Finset.sum_eq_single i
    · exact fun j _ hj => by rw [ht hj.symm,zero_mul]
    · simp
  rw [he,norm_mul,hn,one_mul]

theorem admissible (h : Interpolation K H W) (hd : H.IsDiag) (t : ℝ) :
    Nonincreasing (W t) := by
  intro f _ _ _
  simp [totalModeCost,constant_magnitudes h hd]

/-- The exact compatibility test on an existing interpolation. -/
theorem two_times_iff (h : Interpolation K H W) {θ : ℝ} (hi : Irrational θ) :
    Nonincreasing (W 1) ∧ Nonincreasing (W θ) ↔ H.IsDiag :=
  ⟨fun e => generator_diagonal h (two_times_fix h hi e.1 e.2),
    fun hd => ⟨admissible h hd 1,admissible h hd θ⟩⟩

theorem sector_invariant (h : Interpolation K H W) {θ : ℝ} (hi : Irrational θ)
    (h1 : Nonincreasing (W 1)) (hθ : Nonincreasing (W θ))
    (t : ℝ) (f : Signal8) (S : Finset (Fin 8)) :
    Physics.BornRule.sectorMeasure (W t *ᵥ f) S = Physics.BornRule.sectorMeasure f S := by
  simp [Physics.BornRule.sectorMeasure,constant_magnitudes h ((two_times_iff h hi).mp ⟨h1,hθ⟩)]

end
end RecognitionPhysics.Derivation.Quantum.ModeFlow
