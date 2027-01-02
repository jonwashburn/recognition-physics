import RecognitionPhysics.Derivation.Quantum.QubitGram

/-!
# Separating a proposed identity component

The compact body is the image of square Gram factors with bounded entries.
The displacement from a closest point provides a strict separator.
-/

namespace RecognitionPhysics.Derivation.Quantum.QubitPointwise.Minimax

open RecognitionPhysics.Consciousness.KrausScalarGramRecovery
open RecognitionPhysics.Consciousness.FiniteDecisionRecovery
open RecognitionPhysics.Consciousness.FiniteRecoveryChannel
open RecognitionPhysics.Consciousness.SharpDecisionRecovery
open RecognitionPhysics.Consciousness.CalibratedDecisionRecovery
open RecognitionPhysics.Consciousness.SupremumDecisionRecovery
open RecognitionPhysics.Consciousness.FiniteDecisionRecoveryExamples
open SharpCriterion SharpRate QubitConstant Matrix Reflection
open scoped Kronecker ComplexOrder MatrixOrder

noncomputable section

variable {A B O : Type} [Fintype A] [Fintype B] [Fintype O] [DecidableEq O]

omit [Fintype A] [Fintype O] [DecidableEq O] in
theorem factor_entry {Y : Matrix B (Slots A O) ℂ} (b : B) (j : Slots A O) :
    ‖Y b j‖ ^ 2 ≤ ((Yᴴ * Y) j j).re := by
  simp only [Matrix.mul_apply, conjTranspose_apply, Complex.re_sum]
  have z (w : ℂ) : (star w * w).re = ‖w‖ ^ 2 := by
    rw [Complex.sq_norm, ← Complex.ofReal_re (Complex.normSq w)]
    simp only [Complex.normSq_eq_conj_mul_self, Complex.star_def]
  simp_rw [z]
  exact Finset.single_le_sum (f := fun i => ‖Y i j‖ ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ _)

theorem factor_bound {Y : Frame A O} (hm : mass (Yᴴ * Y) ≤ 1)
    (hd : marginal (Yᴴ * Y) = 1) (b j : Slots A O) : ‖Y b j‖ ≤ 1 := by
  have hp := posSemidef_conjTranspose_mul_self Y
  have hn (i) : 0 ≤ ((Yᴴ*Y) i i).re := (Complex.nonneg_iff.mp hp.diag_nonneg).1
  have h : ((Yᴴ*Y) j j).re ≤ 1 := by
    rcases j with a|⟨k,o⟩
    · exact (Finset.single_le_sum (f := fun a => ((Yᴴ*Y) (.inl a) (.inl a)).re)
        (fun _ _ => hn _) (Finset.mem_univ a)).trans hm
    · have hh := congrArg (fun M : Matrix O O ℂ => (M o o).re) hd
      simp only [marginal, of_apply, Complex.re_sum, Matrix.one_apply_eq, Complex.one_re] at hh
      exact (Finset.single_le_sum
        (f := fun i => ((Yᴴ*Y) (.inr (i,o)) (.inr (i,o))).re)
        (fun _ _ => hn _) (Finset.mem_univ k)).trans hh.le
  nlinarith only [h, factor_entry (Y := Y) b j]

theorem body_compact (K : A → Matrix O (Fin 2) ℂ) : IsCompact (body K) := by
  classical
  let S := {Y : Frame A O | mass (Yᴴ*Y) ≤ 1 ∧ marginal (Yᴴ*Y) = 1}
  have hc : IsClosed S := by
    apply IsClosed.inter
    · exact isClosed_le (f := fun Y : Frame A O => mass (Yᴴ*Y)) (by unfold mass; fun_prop)
        continuous_const
    · apply isClosed_eq (g := fun _ => (1 : Matrix O O ℂ)) _ continuous_const
      apply continuous_matrix
      intro i j
      simp only [marginal,of_apply]
      fun_prop
  have hb : IsCompact {Y : Frame A O | ∀ b j, Y b j ∈ Metric.closedBall (0 : ℂ) 1} := by
    exact isCompact_pi_infinite (fun _ => isCompact_pi_infinite (fun _ => isCompact_closedBall _ _))
  have hs := hb.of_isClosed_subset hc (by
    intro Y hY i j
    simpa only [Metric.mem_closedBall, dist_zero_right] using factor_bound hY.1 hY.2 i j)
  have he : body K = (fun Y : Frame A O => cross K (Yᴴ*Y)) '' S := by
    ext X
    constructor
    · rintro ⟨M,⟨hp,hm,hd⟩,rfl⟩
      obtain ⟨Y,rfl⟩ : ∃ Y : Frame A O, M = Yᴴ*Y :=
        CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (Matrix.nonneg_iff_posSemidef.mpr hp)
      exact ⟨Y,⟨hm,hd⟩,rfl⟩
    · rintro ⟨Y,⟨hm,hd⟩,rfl⟩
      exact ⟨Yᴴ*Y,⟨posSemidef_conjTranspose_mul_self _,hm,hd⟩,rfl⟩
  rw [he]
  apply hs.image
  apply continuous_matrix
  intro i j
  simp only [cross,Matrix.sum_apply,Matrix.mul_apply,of_apply]
  fun_prop

def evaluate (W X : Q) := (Wᴴ * X).trace.re

theorem small_parameter {a b : ℝ} (hb : 0 ≤ b)
    (h : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → t * (a - t*b) ≤ 0) : a ≤ 0 := by
  by_contra! ha
  let u := min 1 (a / (b+1))
  have hu : 0 < u := lt_min one_pos (by positivity)
  have hv : u * (b+1) ≤ a := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  exact (mul_pos hu (by linarith only [hu,hv] : 0 < a - u*b)).not_ge
    (h u hu.le (min_le_left _ _))

theorem distance_expansion (W D : Q) (t : ℝ) :
    energy (W - t • D) = energy W - t*(2*evaluate W D - t*energy D) := by
  have h : (Dᴴ * W).trace.re = (Wᴴ * D).trace.re := by
    rw [← show (Wᴴ * D)ᴴ = Dᴴ * W by simp, trace_conjTranspose]
    rfl
  simp only [energy, evaluate, conjTranspose_sub, conjTranspose_smul, star_trivial,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, trace_sub, trace_smul,
    Complex.sub_re, Complex.smul_re, smul_eq_mul, h]
  ring

theorem separate (K : A → Matrix O (Fin 2) ℂ) (Z : Q) (hz : Z ∉ body K) :
    ∃ W : Q, ∀ X ∈ body K, evaluate W X < evaluate W Z := by
  obtain ⟨Y,hy,h⟩ := (body_compact K).exists_isMinOn ⟨_,zero_mem K⟩
    (f := fun Y => energy (Z-Y)) (by unfold energy; fun_prop)
  let W := Z-Y
  have hp : 0 < energy W := (energy_nonneg W).lt_of_ne (by
    intro h
    have he : Z = Y := sub_eq_zero.mp ((energy_zero_iff W).mp h.symm)
    exact hz (he ▸ hy))
  refine ⟨W,?_⟩
  intro X hx
  have hle : 2 * evaluate W (X-Y) ≤ 0 := by
    apply small_parameter (energy_nonneg (X-Y))
    intro t ht hu
    have hc := body_convex K hy hx (sub_nonneg.mpr hu) ht (sub_add_cancel 1 t)
    have hm : energy W ≤ energy (W - t • (X-Y)) := by
      rw [show W - t • (X-Y) = Z - ((1-t) • Y + t • X) by unfold W; module]
      exact h hc
    rw [distance_expansion] at hm
    linarith
  have he : energy W = evaluate W (Z-Y) := rfl
  rw [he] at hp
  simp only [evaluate,Matrix.mul_sub,trace_sub,Complex.sub_re] at hp hle ⊢
  linarith

end
end RecognitionPhysics.Derivation.Quantum.QubitPointwise.Minimax
