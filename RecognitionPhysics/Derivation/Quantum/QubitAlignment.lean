import RecognitionPhysics.Derivation.Quantum.QubitSignal

/-!
# Aligning a unital qubit channel

Maximize the sum of the squared Kraus traces by one output unitary.
Unitality and trace preservation make the weighted sum of the corrected
Kraus matrices scalar. This extracts an exact identity component.
-/

namespace RecognitionPhysics.Derivation.Quantum.QubitPointwise.WeakSignal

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

variable {A : Type} [Fintype A]

def strength (K : A → Q) : ℝ :=
  ∑ i, (star (K i).trace * (K i).trace).re

def moment (K : A → Q) : Q :=
  ∑ i, star (K i).trace • K i

def rotate (U : Q) (K : A → Q) (i : A) := U * K i

theorem moment_trace (K : A → Q) : (moment K).trace = (strength K : ℂ) := by
  simp only [moment, strength, trace_sum, trace_smul, smul_eq_mul, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Complex.ext <;> simp
  ring

theorem moment_one (X : Q) :
    star X.trace • X + (star X.trace • X)ᴴ =
      Xᴴ * X + X * Xᴴ + (star X.trace * X.trace - (Xᴴ * X).trace) • (1 : Q) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, trace, Fin.sum_univ_two] <;> ring

theorem moment_unital {K : A → Q} (ht : KrausTracePreserving K)
    (hu : krausReport K 1 = 1) :
    moment K + (moment K)ᴴ = (strength K : ℂ) • (1 : Q) := by
  change ∑ i, (K i)ᴴ * K i = (1 : Q) at ht
  simp only [krausReport, Matrix.mul_one] at hu
  have hm := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => moment_one (K i))
  simp only [Finset.sum_add_distrib, ht, hu, ← Finset.sum_smul, Finset.sum_sub_distrib,
    ← trace_sum, ← conjTranspose_sum] at hm
  rw [← moment_trace]
  simp only [moment, trace_sum, trace_smul, smul_eq_mul]
  rw [hm]
  rw [show (1 : Q).trace = (2 : ℂ) by simp [trace],
    show (1 : Q) + 1 = (2 : ℂ) • (1 : Q) by rw [two_smul], ← add_smul, add_sub_cancel]

open scoped Matrix.Norms.L2Operator in
theorem maximize (K : A → Q) :
    ∃ U ∈ unitary Q, ∀ V ∈ unitary Q,
      strength (rotate V K) ≤ strength (rotate U K) := by
  letI : CStarAlgebra Q := {}
  letI : ProperSpace Q := FiniteDimensional.proper ℂ _
  have hc : IsCompact (unitary Q : Set Q) := by
    apply (isCompact_closedBall (0 : Q) 1).of_isClosed_subset isClosed_unitary
    intro U hu
    simpa only [Metric.mem_closedBall, dist_zero_right] using
      (CStarRing.norm_of_mem_unitary hu).le
  have hn : (unitary Q : Set Q).Nonempty := ⟨1, (unitary Q).one_mem⟩
  have hf : Continuous (fun U => strength (rotate U K)) := by
    unfold strength rotate
    fun_prop
  exact hc.exists_isMaxOn hn hf.continuousOn

theorem moment_optimal {K : A → Q}
    (h : ∀ U ∈ unitary Q, strength (rotate U K) ≤ strength K)
    (V : Q) (hv : V ∈ unitary Q) : (V * moment K).trace.re ≤ strength K := by
  have hm : (V * moment K).trace.re * 2 ≤ strength (rotate V K) + strength K := by
    simp only [moment, Matrix.mul_sum, Matrix.mul_smul, trace_sum, trace_smul,
      smul_eq_mul, Complex.re_sum, Finset.sum_mul, strength, rotate, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
    nlinarith only [sq_nonneg ((K i).trace.re - (V * K i).trace.re),
      sq_nonneg ((K i).trace.im - (V * K i).trace.im)]
  linarith only [hm, h V hv]

def pair (z w : ℂ) : Q := !![z, w; -(star w), star z]

theorem moment_pair {K : A → Q} (ht : KrausTracePreserving K)
    (hu : krausReport K 1 = 1) :
    moment K = pair (moment K 0 0) (moment K 0 1) := by
  have h := moment_unital ht hu
  rw [← moment_trace] at h
  have h₁ := congrFun (congrFun h 1) 0
  have h₂ := congrFun (congrFun h 0) 0
  simp [trace, Fin.sum_univ_two] at h₁ h₂
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pair]
  · exact eq_neg_of_add_eq_zero_left h₁
  · exact h₂.symm

def mass (z w : ℂ) : ℝ := z.re^2 + z.im^2 + w.re^2 + w.im^2

theorem pair_square (z w : ℂ) :
    (pair z w)ᴴ * pair z w = mass z w • (1 : Q) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pair, Matrix.mul_apply, Fin.sum_univ_two, mass, sq] <;>
    apply Complex.ext <;> simp <;> ring

theorem pair_unit {z w : ℂ} (h : 0 < mass z w) :
    ((Real.sqrt (mass z w))⁻¹ • (pair z w)ᴴ) ∈ unitary Q := by
  have he : ((Real.sqrt (mass z w))⁻¹ • (pair z w)ᴴ) *
      ((Real.sqrt (mass z w))⁻¹ • (pair z w)ᴴ)ᴴ = (1 : Q) := by
    rw [conjTranspose_smul, star_trivial, conjTranspose_conjTranspose, Matrix.smul_mul,
      Matrix.mul_smul, pair_square, smul_smul, smul_smul,
      ← mul_inv, Real.mul_self_sqrt h.le, inv_mul_cancel₀ h.ne', one_smul]
  exact ⟨Matrix.mul_eq_one_comm.mp he, he⟩


theorem aligned_moment {K : A → Q} (ht : KrausTracePreserving K)
    (hu : krausReport K 1 = 1)
    (h : ∀ U ∈ unitary Q, strength (rotate U K) ≤ strength K) :
    moment K = ((strength K : ℂ) / 2) • (1 : Q) := by
  let z := moment K 0 0
  let w := moment K 0 1
  have he : moment K = pair z w := moment_pair ht hu
  have htr := congrArg Complex.re (moment_trace K)
  rw [he] at htr
  simp [pair, trace, Fin.sum_univ_two] at htr
  have hq : mass z w ≤ z.re ^ 2 := by
    by_cases hp : 0 < mass z w
    · have hh := moment_optimal h _ (pair_unit hp)
      rw [he,Matrix.smul_mul,pair_square,smul_smul,trace_smul,Complex.smul_re,
        show (1 : Q).trace = (2 : ℂ) by simp [trace]] at hh
      have hs : (Real.sqrt (mass z w))⁻¹ * mass z w = Real.sqrt (mass z w) := by
        rw [inv_mul_eq_div, div_eq_iff (Real.sqrt_pos.mpr hp).ne', Real.mul_self_sqrt hp.le]
      rw [hs, smul_eq_mul] at hh
      norm_num at hh
      have hlu : Real.sqrt (mass z w) ≤ z.re := by linarith only [hh,htr]
      nlinarith only [sq_le_sq₀ (Real.sqrt_nonneg _) ((Real.sqrt_nonneg _).trans hlu) |>.2 hlu,
        Real.sq_sqrt hp.le]
    · exact (le_of_not_gt hp).trans (sq_nonneg _)
  unfold mass at hq
  have hi : z.im = 0 := by nlinarith only [hq, sq_nonneg w.re, sq_nonneg w.im]
  have hw : w = 0 := by
    apply Complex.ext <;> simp only [Complex.zero_re, Complex.zero_im]
    · nlinarith only [hq, sq_nonneg z.im, sq_nonneg w.im]
    · nlinarith only [hq, sq_nonneg z.im, sq_nonneg w.re]
  rw [he,hw]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pair] <;>
    apply Complex.ext <;> simp [hi] <;> linarith


theorem alignment {K : A → Q} (ht : KrausTracePreserving K)
    (hu : krausReport K 1 = 1) :
    ∃ U ∈ unitary Q, strength K ≤ strength (rotate U K) ∧
      moment (rotate U K) = ((strength (rotate U K) : ℂ) / 2) • (1 : Q) := by
  obtain ⟨U, hU,h⟩ := maximize K
  have hu₁ : Uᴴ * U = 1 := hU.1
  have hu₂ : U * Uᴴ = 1 := hU.2
  refine ⟨U, hU, ?_, aligned_moment ?_ ?_ ?_⟩
  · simpa only [show rotate (1 : Q) K = K by ext i; simp [rotate]] using h 1 (unitary Q).one_mem
  · change ∑ i, (K i)ᴴ * K i = (1 : Q) at ht
    simpa only [KrausTracePreserving, rotate, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U,
      hu₁,Matrix.one_mul] using ht
  · simp only [krausReport,Matrix.mul_one] at hu
    calc
      _ = U * (∑ i, K i * (K i)ᴴ) * Uᴴ := by
        simp only [krausReport, rotate, Matrix.mul_one, conjTranspose_mul, Matrix.mul_assoc,
          Matrix.mul_sum, Matrix.sum_mul]
      _ = _ := by rw [hu, Matrix.mul_one, hu₂]
  · intro V hV
    simpa only [show rotate (V*U) K = rotate V (rotate U K) by
      ext i; simp [rotate, Matrix.mul_assoc]] using h (V*U) ((unitary Q).mul_mem hV hU)

end
end RecognitionPhysics.Derivation.Quantum.QubitPointwise.WeakSignal
