import RecognitionPhysics.Derivation.Quantum.QubitReflection

/-!
# An exact finite decoder problem

A positive Gram matrix stores the decoder entries and a coefficient vector
of norm at most one. Its two diagonal blocks enforce the constraints. The
cross block gives a linear combination of the composite Kraus matrices.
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

abbrev Slots (A O : Type) := A ⊕ (Fin 2 × O)

abbrev Frame (A O : Type) := Matrix (Slots A O) (Slots A O) ℂ

def mass (M : Frame A O) : ℝ := ∑ a, (M (.inl a) (.inl a)).re

def marginal (M : Frame A O) : Matrix O O ℂ :=
  Matrix.of fun i j => ∑ k, M (.inr (k,i)) (.inr (k,j))

def cross (K : A → Matrix O (Fin 2) ℂ) (M : Frame A O) : Q :=
  ∑ a, (Matrix.of fun i o => M (.inl a) (.inr (i,o))) * K a

def feasible (A O : Type) [Fintype A] [DecidableEq O] : Set (Frame A O) :=
  {M | M.PosSemidef ∧ mass M ≤ 1 ∧ marginal M = 1}

def body (K : A → Matrix O (Fin 2) ℂ) : Set Q := cross K '' feasible A O

def pairRows (R : B → Matrix (Fin 2) O ℂ) (c : B × A → ℂ) : Matrix B (Slots A O) ℂ :=
  Matrix.of fun b p => Sum.elim (fun a => c (b,a)) (fun p => R b p.1 p.2) p

def part {J : Type} [Fintype J] (L : J → Q) (c : J → ℂ) := ∑ j, star (c j) • L j

def size {J : Type} [Fintype J] (c : J → ℂ) : ℝ := ∑ j, (star (c j) * c j).re

omit [Fintype O] [DecidableEq O] in
theorem mass_rows (R : B → Matrix (Fin 2) O ℂ) (c : B × A → ℂ) :
    mass ((pairRows R c)ᴴ * pairRows R c) = size c := by
  simp only [mass, size, pairRows, Matrix.mul_apply, conjTranspose_apply, of_apply,
    Sum.elim_inl, Complex.re_sum, Fintype.sum_prod_type]
  rw [Finset.sum_comm]

omit [Fintype A] [Fintype O] [DecidableEq O] in
theorem marginal_rows (R : B → Matrix (Fin 2) O ℂ) (c : B × A → ℂ) :
    marginal ((pairRows R c)ᴴ * pairRows R c) = ∑ b, (R b)ᴴ * R b := by
  ext i j
  simp only [marginal, pairRows, Matrix.mul_apply, conjTranspose_apply, of_apply,
    Sum.elim_inr, Matrix.sum_apply]
  rw [Finset.sum_comm]

omit [DecidableEq O] in
theorem cross_rows (K : A → Matrix O (Fin 2) ℂ)
    (R : B → Matrix (Fin 2) O ℂ) (c : B × A → ℂ) :
    cross K ((pairRows R c)ᴴ * pairRows R c) = part (compose R K) c := by
  change (∑ a, (Matrix.of fun i o => ((pairRows R c)ᴴ * pairRows R c)
    (.inl a) (.inr (i,o))) * K a) = _
  have h (a : A) : (Matrix.of fun i o => ((pairRows R c)ᴴ * pairRows R c)
      (.inl a) (.inr (i,o))) = ∑ b, star (c (b,a)) • R b := by
    ext
    simp [Matrix.mul_apply, pairRows, Matrix.sum_apply]
  simp only [h, Matrix.sum_mul, Matrix.smul_mul, part, compose, Fintype.sum_prod_type]
  rw [Finset.sum_comm]

theorem rows_feasible {R : B → Matrix (Fin 2) O ℂ} (hr : KrausTracePreserving R)
    {c : B × A → ℂ} (hc : size c ≤ 1) :
    (pairRows R c)ᴴ * pairRows R c ∈ feasible A O :=
  ⟨posSemidef_conjTranspose_mul_self _, (mass_rows R c).le.trans hc,
   (marginal_rows R c).trans hr⟩

theorem part_mem (K : A → Matrix O (Fin 2) ℂ) {R : B → Matrix (Fin 2) O ℂ}
    (hr : KrausTracePreserving R) {c : B × A → ℂ} (hc : size c ≤ 1) :
    part (compose R K) c ∈ body K :=
  ⟨_, rows_feasible hr hc, cross_rows K R c⟩

theorem realize {K : A → Matrix O (Fin 2) ℂ} {X : Q} (h : X ∈ body K) :
    ∃ (R : Slots A O → Matrix (Fin 2) O ℂ) (c : Slots A O × A → ℂ),
      KrausTracePreserving R ∧ size c ≤ 1 ∧ part (compose R K) c = X := by
  classical
  obtain ⟨M,⟨hp,hm,hd⟩,rfl⟩ := h
  obtain ⟨Y,rfl⟩ : ∃ Y : Frame A O, M = Yᴴ*Y :=
    CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (Matrix.nonneg_iff_posSemidef.mpr hp)
  let R (b : Slots A O) := Matrix.of fun (i : Fin 2) (o : O) => Y b (.inr (i,o))
  let c (p : Slots A O × A) := Y p.1 (.inl p.2)
  have hy : Y = pairRows R c := by
    ext b x
    cases x <;> rfl
  rw [hy, mass_rows] at hm
  rw [hy, marginal_rows] at hd
  exact ⟨R,c,hd,hm,by rw [hy, cross_rows]⟩

def discard (O : Type) [DecidableEq O] (o : O) : Matrix (Fin 2) O ℂ := single 0 o 1

theorem discard_tp (O : Type) [Fintype O] [DecidableEq O] :
    KrausTracePreserving (discard O) := by
  simp only [KrausTracePreserving, discard, conjTranspose_single, star_one,
    single_mul_single_same, one_mul]
  ext i j
  simp only [Matrix.sum_apply, Matrix.single, of_apply, Matrix.one_apply, ite_and,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem zero_mem (K : A → Matrix O (Fin 2) ℂ) : 0 ∈ body K := by
  simpa [part] using part_mem K (discard_tp O)
    (c := fun _ => 0) (by simp [size])

theorem body_convex (K : A → Matrix O (Fin 2) ℂ) : Convex ℝ (body K) := by
  rintro X ⟨M,⟨hm,hm₁,hm₂⟩,rfl⟩ Y ⟨N,⟨hn,hn₁,hn₂⟩,rfl⟩ a b ha hb hab
  refine ⟨a • M + b • N, ⟨(hm.smul ha).add (hn.smul hb), ?_, ?_⟩, ?_⟩
  · have h : mass (a • M + b • N) = a * mass M + b * mass N := by
      simp [mass, Finset.mul_sum, Finset.sum_add_distrib]
    rw [h]
    linarith only [mul_le_mul_of_nonneg_left hm₁ ha, mul_le_mul_of_nonneg_left hn₁ hb,hab]
  · have h : marginal (a • M + b • N) = a • marginal M + b • marginal N := by
      ext
      simp [marginal, Finset.sum_add_distrib]
    rw [h,hm₂,hn₂,← add_smul,hab,one_smul]
  · ext
    simp [cross, Matrix.mul_apply, add_mul, mul_assoc,
      Matrix.sum_apply, Finset.sum_add_distrib, Finset.smul_sum]

end
end RecognitionPhysics.Derivation.Quantum.QubitPointwise.Minimax
