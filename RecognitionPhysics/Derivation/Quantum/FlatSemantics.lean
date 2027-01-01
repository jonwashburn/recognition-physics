import Mathlib
import RecognitionPhysics.Derivation.Quantum.RegisterOperators
import RecognitionPhysics.Derivation.Quantum.TwoChannelLieClosure

/-!
# A matrix path through a cyclic permutation

These identities concern the stated finite matrices, their products,
their adjoints and the derivative of a one-parameter family.
-/

namespace RecognitionPhysics.Derivation
namespace Quantum
namespace FlatSemantics

open Matrix RegisterOperators RecognitionPhysics.Quantum.SuGeneration
open TwoChannelLieClosure (M8 cyc S8 F8 sgn flip Sym8 P8)

noncomputable section

theorem cyc_mulVec_i (i j k : Fin 8) (hij : i ≠ j) (hik : i ≠ k) (v : Fin 8 → ℂ) :
    (cyc i j k *ᵥ v) i = v j - v k := by
  simp only [cyc, R, Matrix.add_mulVec, single_mulVec, Pi.add_apply, Function.update_apply,
    Pi.zero_apply]
  simp [hij, hik, Ne.symm hij, Ne.symm hik]
  ring

theorem cyc_mulVec_j (i j k : Fin 8) (hij : i ≠ j) (hjk : j ≠ k) (v : Fin 8 → ℂ) :
    (cyc i j k *ᵥ v) j = v k - v i := by
  simp only [cyc, R, Matrix.add_mulVec, single_mulVec, Pi.add_apply, Function.update_apply,
    Pi.zero_apply]
  simp [hij, hjk, Ne.symm hij, Ne.symm hjk]
  ring

theorem cyc_mulVec_k (i j k : Fin 8) (hik : i ≠ k) (hjk : j ≠ k) (v : Fin 8 → ℂ) :
    (cyc i j k *ᵥ v) k = v i - v j := by
  simp only [cyc, R, Matrix.add_mulVec, single_mulVec, Pi.add_apply, Function.update_apply,
    Pi.zero_apply]
  simp [hik, hjk, Ne.symm hik, Ne.symm hjk]
  ring

theorem cyc_mulVec_other {i j k m : Fin 8} (hmi : m ≠ i) (hmj : m ≠ j) (hmk : m ≠ k)
    (v : Fin 8 → ℂ) : (cyc i j k *ᵥ v) m = 0 := by
  simp only [cyc, R, Matrix.add_mulVec, single_mulVec, Pi.add_apply, Function.update_apply,
    Pi.zero_apply]
  simp [hmi, hmj, hmk]

def B (i j k : Fin 8) : M8 := ((Real.sqrt 3 / 3 : ℝ) : ℂ) • cyc i j k

theorem sqrt3_sq : ((Real.sqrt 3 : ℝ) : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) = 3 := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

theorem c3_sq : (((Real.sqrt 3 / 3 : ℝ)) : ℂ) * (((Real.sqrt 3 / 3 : ℝ)) : ℂ) = 1 / 3 := by
  push_cast
  rw [div_mul_div_comm, sqrt3_sq]
  norm_num

theorem B_mulVec_i (i j k : Fin 8) (hij : i ≠ j) (hik : i ≠ k) (v : Fin 8 → ℂ) :
    (B i j k *ᵥ v) i = ((Real.sqrt 3 / 3 : ℝ) : ℂ) * (v j - v k) := by
  simp only [B, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, cyc_mulVec_i i j k hij hik]

theorem B_mulVec_j (i j k : Fin 8) (hij : i ≠ j) (hjk : j ≠ k) (v : Fin 8 → ℂ) :
    (B i j k *ᵥ v) j = ((Real.sqrt 3 / 3 : ℝ) : ℂ) * (v k - v i) := by
  simp only [B, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, cyc_mulVec_j i j k hij hjk]

theorem B_mulVec_k (i j k : Fin 8) (hik : i ≠ k) (hjk : j ≠ k) (v : Fin 8 → ℂ) :
    (B i j k *ᵥ v) k = ((Real.sqrt 3 / 3 : ℝ) : ℂ) * (v i - v j) := by
  simp only [B, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, cyc_mulVec_k i j k hik hjk]

theorem B_mulVec_other {i j k m : Fin 8} (hmi : m ≠ i) (hmj : m ≠ j) (hmk : m ≠ k)
    (v : Fin 8 → ℂ) : (B i j k *ᵥ v) m = 0 := by
  simp only [B, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, cyc_mulVec_other hmi hmj hmk,
    mul_zero]

theorem B_sq_mulVec_i (i j k : Fin 8) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (w : Fin 8 → ℂ) : (B i j k *ᵥ (B i j k *ᵥ w)) i = (1 / 3) * (w j + w k - 2 * w i) := by
  rw [B_mulVec_i i j k hij hik (B i j k *ᵥ w), B_mulVec_j i j k hij hjk,
    B_mulVec_k i j k hik hjk]
  linear_combination (w j + w k - 2 * w i) * c3_sq

theorem B_sq_mulVec_j (i j k : Fin 8) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (w : Fin 8 → ℂ) : (B i j k *ᵥ (B i j k *ᵥ w)) j = (1 / 3) * (w k + w i - 2 * w j) := by
  rw [B_mulVec_j i j k hij hjk (B i j k *ᵥ w), B_mulVec_k i j k hik hjk,
    B_mulVec_i i j k hij hik]
  linear_combination (w k + w i - 2 * w j) * c3_sq

theorem B_sq_mulVec_k (i j k : Fin 8) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (w : Fin 8 → ℂ) : (B i j k *ᵥ (B i j k *ᵥ w)) k = (1 / 3) * (w i + w j - 2 * w k) := by
  rw [B_mulVec_k i j k hik hjk (B i j k *ᵥ w), B_mulVec_i i j k hij hik,
    B_mulVec_j i j k hij hjk]
  linear_combination (w i + w j - 2 * w k) * c3_sq

theorem B_cube (i j k : Fin 8) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    B i j k * (B i j k * B i j k) = -B i j k := by
  have key : ∀ (w : Fin 8 → ℂ), B i j k *ᵥ (B i j k *ᵥ (B i j k *ᵥ w)) = -(B i j k *ᵥ w) := by
    intro w
    funext m
    by_cases hmi : m = i
    · rw [hmi, B_mulVec_i i j k hij hik (B i j k *ᵥ (B i j k *ᵥ w)),
        B_sq_mulVec_j i j k hij hjk hik, B_sq_mulVec_k i j k hij hjk hik,
        Pi.neg_apply, B_mulVec_i i j k hij hik]
      ring
    · by_cases hmj : m = j
      · rw [hmj, B_mulVec_j i j k hij hjk (B i j k *ᵥ (B i j k *ᵥ w)),
          B_sq_mulVec_k i j k hij hjk hik, B_sq_mulVec_i i j k hij hjk hik,
          Pi.neg_apply, B_mulVec_j i j k hij hjk]
        ring
      · by_cases hmk : m = k
        · rw [hmk, B_mulVec_k i j k hik hjk (B i j k *ᵥ (B i j k *ᵥ w)),
            B_sq_mulVec_i i j k hij hjk hik, B_sq_mulVec_j i j k hij hjk hik,
            Pi.neg_apply, B_mulVec_k i j k hik hjk]
          ring
        · rw [B_mulVec_other hmi hmj hmk, Pi.neg_apply, B_mulVec_other hmi hmj hmk, neg_zero]
  refine Matrix.ext_of_mulVec_single (fun c => ?_)
  have h := key (Pi.single c 1)
  simpa only [Matrix.mulVec_mulVec, Matrix.neg_mulVec] using h

theorem B_conjTranspose (i j k : Fin 8) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    (B i j k)ᴴ = -B i j k := by
  unfold B
  rw [Matrix.conjTranspose_smul, TwoChannelLieClosure.cyc_conjTranspose i j k hij hjk hik,
    smul_neg]
  congr 2
  simp

theorem B_trace (i j k : Fin 8) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    (B i j k).trace = 0 := by
  unfold B
  rw [Matrix.trace_smul, TwoChannelLieClosure.cyc_trace i j k hij hjk hik, smul_zero]

theorem B_mem_su (i j k : Fin 8) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    B i j k ∈ (su : LieSubalgebra ℝ M8) :=
  ⟨B_conjTranspose i j k hij hjk hik, B_trace i j k hij hjk hik⟩

def braidMatrix (i j k : Fin 8) (θ : ℝ) : M8 :=
  1 + ((Real.sin θ : ℝ) : ℂ) • B i j k + ((1 - Real.cos θ : ℝ) : ℂ) • (B i j k * B i j k)

@[simp] theorem braidMatrix_zero (i j k : Fin 8) : braidMatrix i j k 0 = 1 := by
  simp [braidMatrix]

theorem braidMatrix_eq_cyc (i j k : Fin 8) (θ : ℝ) :
    braidMatrix i j k θ =
      1 + ((Real.sqrt 3 * Real.sin θ / 3 : ℝ) : ℂ) • cyc i j k
        + (((1 - Real.cos θ) / 3 : ℝ) : ℂ) • (cyc i j k * cyc i j k) := by
  unfold braidMatrix B
  rw [smul_mul_smul_comm, c3_sq, smul_smul, smul_smul]
  congr 2 <;> push_cast <;> ring

theorem rot_mul_rot {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ)
    (hX : X * (X * X) = -X) (a₁ b₁ a₂ b₂ : ℂ) :
    (1 + a₁ • X + b₁ • (X * X)) * (1 + a₂ • X + b₂ • (X * X)) =
      1 + (a₁ + a₂ - a₁ * b₂ - b₁ * a₂) • X + (b₁ + b₂ + a₁ * a₂ - b₁ * b₂) • (X * X) := by
  have hX3' : X * X * X = -X := by rw [mul_assoc]; exact hX
  have hX4 : X * X * (X * X) = -(X * X) := by rw [mul_assoc, hX, mul_neg]
  simp only [mul_add, add_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul,
    smul_add, hX, hX3', hX4, smul_neg]
  module

theorem braidMatrix_add (i j k : Fin 8) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (s t : ℝ) :
    braidMatrix i j k (s + t) = braidMatrix i j k s * braidMatrix i j k t := by
  have h1 : ((Real.sin (s + t) : ℝ) : ℂ) =
      ((Real.sin s : ℝ) : ℂ) + ((Real.sin t : ℝ) : ℂ)
        - ((Real.sin s : ℝ) : ℂ) * ((1 - Real.cos t : ℝ) : ℂ)
        - ((1 - Real.cos s : ℝ) : ℂ) * ((Real.sin t : ℝ) : ℂ) := by
    rw [Real.sin_add]
    push_cast
    ring
  have h2 : ((1 - Real.cos (s + t) : ℝ) : ℂ) =
      ((1 - Real.cos s : ℝ) : ℂ) + ((1 - Real.cos t : ℝ) : ℂ)
        + ((Real.sin s : ℝ) : ℂ) * ((Real.sin t : ℝ) : ℂ)
        - ((1 - Real.cos s : ℝ) : ℂ) * ((1 - Real.cos t : ℝ) : ℂ) := by
    rw [Real.cos_add]
    push_cast
    ring
  unfold braidMatrix
  rw [rot_mul_rot (B i j k) (B_cube i j k hij hjk hik), h1, h2]

theorem braidMatrix_conjTranspose (i j k : Fin 8) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (θ : ℝ) : (braidMatrix i j k θ)ᴴ = braidMatrix i j k (-θ) := by
  unfold braidMatrix
  have hB := B_conjTranspose i j k hij hjk hik
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hB,
    Real.sin_neg, Real.cos_neg]
  simp only [Complex.star_def, Complex.conj_ofReal, neg_mul_neg, smul_neg]
  push_cast
  module

theorem braidMatrix_unitary (i j k : Fin 8) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (θ : ℝ) :
    (braidMatrix i j k θ)ᴴ * braidMatrix i j k θ = 1 := by
  rw [braidMatrix_conjTranspose i j k hij hjk hik, ← braidMatrix_add i j k hij hjk hik,
    neg_add_cancel, braidMatrix_zero]

theorem braidMatrix_hasDerivAt_zero (i j k : Fin 8) (a b : Fin 8) :
    HasDerivAt (fun θ : ℝ => braidMatrix i j k θ a b) (B i j k a b) 0 := by
  have hsin : HasDerivAt (fun θ : ℝ => ((Real.sin θ : ℝ) : ℂ)) 1 0 := by
    simpa using (Real.hasDerivAt_sin 0).ofReal_comp
  have hcos : HasDerivAt (fun θ : ℝ => ((1 - Real.cos θ : ℝ) : ℂ)) 0 0 := by
    have h := (hasDerivAt_const (x := (0 : ℝ)) (c := (1 : ℝ))).sub (Real.hasDerivAt_cos 0)
    simpa using h.ofReal_comp
  have h0 : (fun θ : ℝ => braidMatrix i j k θ a b) =
      fun θ : ℝ => (1 : M8) a b +
        (((Real.sin θ : ℝ) : ℂ) * B i j k a b +
          ((1 - Real.cos θ : ℝ) : ℂ) * (B i j k * B i j k) a b) := by
    funext θ
    simp [braidMatrix, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_assoc]
  rw [h0]
  simpa using ((hsin.mul_const (B i j k a b)).add
    (hcos.mul_const ((B i j k * B i j k) a b))).const_add ((1 : M8) a b)

theorem ent_conjTranspose {n : ℕ} {k l : Fin n} (h : k ≠ l) :
    (ent k l)ᴴ = (Real.sqrt 2 / 2 : ℝ) • (1 - Complex.I • crossing k l) := by
  unfold ent
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
    Matrix.conjTranspose_smul, crossing_conjTranspose h, star_trivial, Complex.star_def,
    Complex.conj_I, neg_smul, sub_eq_add_neg]

theorem ent_sq {n : ℕ} {k l : Fin n} (h : k ≠ l) :
    ent k l * ent k l = Complex.I • crossing k l := by
  have hs : (Real.sqrt 2 / 2 : ℝ) * (Real.sqrt 2 / 2 : ℝ) = 1 / 2 := by
    rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]; norm_num
  have h1 : (1 + Complex.I • crossing k l) * (1 + Complex.I • crossing k l) =
      (2 : ℂ) • (Complex.I • crossing k l) := by
    rw [add_mul, one_mul, mul_add, mul_one, smul_mul_smul_comm, crossing_mul_self h,
      Complex.I_mul_I, neg_one_smul, two_smul]
    abel
  unfold ent
  rw [smul_mul_smul_comm, hs, h1, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
  push_cast
  rw [show ((1 : ℂ) / 2) * 2 = 1 by norm_num, one_smul]

theorem ent_cube {n : ℕ} {k l : Fin n} (h : k ≠ l) :
    ent k l * ent k l * ent k l = (-1 : ℂ) • (ent k l)ᴴ := by
  rw [ent_sq h, ent_conjTranspose h]
  unfold ent
  rw [mul_smul_comm, smul_comm (-1 : ℂ)]
  congr 1
  rw [mul_add, mul_one, smul_mul_smul_comm, crossing_mul_self h, Complex.I_mul_I, neg_one_smul,
    neg_one_smul, sub_eq_add_neg, neg_add, neg_neg, add_comm]

end

end FlatSemantics
end Quantum
end RecognitionPhysics.Derivation
