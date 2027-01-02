import RecognitionPhysics.Derivation.Quantum.QubitGram

/-!
# A Gram witness gives recovery with every reference

Subtract the selected identity component from each composite Kraus
matrix. The sum of the remaining squares gives a positive error term.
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

def leakage (L : A → Q) (c : A → ℂ) (W : Q) : Option A → Q
  | none => Real.sqrt (1 - size c) • W
  | some a => L a - c a • W

theorem deviation (Y X W : Q) (z : ℂ) :
    (Y - z • W) * X * (Y - z • W)ᴴ =
      Y * X * Yᴴ - (star z • Y) * X * Wᴴ - W * X * (star z • Y)ᴴ +
        (star z * z).re • (W * X * Wᴴ) := by
  have hc : ((star z * z).re : ℂ) = z * star z := by
    apply Complex.ext <;> simp
    ring
  have scale (a : ℝ) (M : Q) : a • M = (a : ℂ) • M := by ext; simp
  rw [scale,hc]
  simp only [conjTranspose_sub, conjTranspose_smul, star_star, Matrix.sub_mul,
    Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_smul]
  rw [mul_comm z (star z)]
  abel

theorem split (L : A → Q) {c : A → ℂ} (hc : size c ≤ 1) (X : Q) :
    krausReport L X = part L c * X * (part L c)ᴴ + krausReport (leakage L c (part L c)) X := by
  let W := part L c
  have hn : leakage L c W none * X * (leakage L c W none)ᴴ =
      (1-size c) • (W * X * Wᴴ) := by
    simp only [leakage, conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, Real.mul_self_sqrt (sub_nonneg.mpr hc)]
  have hs : ∑ a, leakage L c W (some a) * X * (leakage L c W (some a))ᴴ =
      krausReport L X - W * X * Wᴴ - W * X * Wᴴ + size c • (W * X * Wᴴ) := by
    simp only [leakage, deviation, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Matrix.sum_mul, ← Matrix.mul_sum, ← conjTranspose_sum, ← Finset.sum_smul]
    rfl
  change _ = W * X * Wᴴ + krausReport (leakage L c W) X
  rw [show krausReport (leakage L c W) X = _ from Fintype.sum_option
    (fun i => leakage L c W i * X * (leakage L c W i)ᴴ), hn, hs]
  rw [sub_smul,one_smul]
  abel

theorem scaled_split (L : A → Q) {c : A → ℂ} (hc : size c ≤ 1) {r : ℝ}
    (he : part L c = r • (1 : Q)) (X : Q) :
    krausReport L X = r^2 • X + krausReport (leakage L c (part L c)) X := by
  rw [split L hc, he, conjTranspose_smul, star_trivial, conjTranspose_one,
    Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, sq]

theorem recover_part [DecidableEq A] [DecidableEq B] {K : A → Matrix O (Fin 2) ℂ}
    {R : B → Matrix (Fin 2) O ℂ} (hk : KrausTracePreserving K)
    (hr : KrausTracePreserving R) {c : B × A → ℂ} (hc : size c ≤ 1)
    {r : ℝ} (he : part (compose R K) c = r • (1 : Q)) : Recovers K R (1-r^2) := by
  let D := leakage (compose R K) c (part (compose R K) c)
  have eq (Y : Q) : krausReport R (krausReport K Y) = r^2 • Y + krausReport D Y := by
    rw [← report_compose]
    exact scaled_split _ hc he Y
  refine ⟨hr,?_⟩
  intro d X hx
  have h : krausReport (referenceKraus R d) (krausReport (referenceKraus K d) X) =
      r^2 • X + krausReport (referenceKraus D d) X := by
    ext ⟨i,r⟩ ⟨j,s⟩
    have hz := reference_slice R d (krausReport (referenceKraus K d) X) r s
    rw [reference_slice K d X r s,eq,← reference_slice D d X r s] at hz
    exact congrFun (congrFun hz i) j
  refine noisy_event (referenceKraus D d) _ _ hx ?_ _ ?_
  · rw [krausReport_trace _ (referenceKraus_complete _ hr d),
      krausReport_trace _ (referenceKraus_complete _ hk d),hx.2]
  · rw [h,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul,Matrix.mul_one]
    module

theorem recover_body [DecidableEq A] {K : A → Matrix O (Fin 2) ℂ}
    (hk : KrausTracePreserving K) {r : ℝ} (h : r • (1 : Q) ∈ body K) :
    ∃ R : Slots A O → Matrix (Fin 2) O ℂ, Recovers K R (1-r^2) := by
  obtain ⟨R,c,hr,hc,he⟩ := realize h
  exact ⟨R, recover_part hk hr hc he⟩

end
end RecognitionPhysics.Derivation.Quantum.QubitPointwise.Minimax
