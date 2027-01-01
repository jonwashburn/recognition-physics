import Mathlib.Analysis.Fourier.ZMod
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic

noncomputable section
namespace RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativeSpatialTorusFourier
open Matrix
open scoped BigOperators ComplexConjugate
set_option maxHeartbeats 1000000

abbrev Site (N : ℕ) := Fin 3 → ZMod N
abbrev Operator (N : ℕ) := Matrix (Site N) (Site N) ℂ
variable {N : ℕ} [NeZero N]

def character (k : Site N) : AddChar (Site N) ℂ where
  toFun x := ZMod.stdAddChar (∑ i, x i * k i)
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, AddChar.map_add_eq_mul]

@[simp] theorem character_apply (k x : Site N) :
    character k x = ZMod.stdAddChar (∑ i, x i * k i) := rfl

@[simp] theorem character_zero (x : Site N) : character (0 : Site N) x = 1 := by
  simp [character]

theorem character_single (k : Site N) (i : Fin 3) :
    character k (Pi.single i 1) = ZMod.stdAddChar (k i) := by
  simp [character, Pi.single_apply]

theorem character_nontrivial {k : Site N} (hk : k ≠ 0) : character k ≠ 1 := by
  obtain ⟨i, hi⟩ : ∃ i, k i ≠ 0 := by
    by_contra h
    push_neg at h
    exact hk (funext h)
  apply AddChar.ne_one_iff.mpr
  refine ⟨Pi.single i 1, ?_⟩
  rw [character_single]
  intro h
  apply hi
  exact ZMod.injective_stdAddChar (by simpa using h)

theorem character_sum (k : Site N) :
    ∑ x, character k x = if k = 0 then (Fintype.card (Site N) : ℂ) else 0 := by
  split_ifs with h
  · subst k
    simp
  · exact AddChar.sum_eq_zero_of_ne_one (character_nontrivial h)

theorem character_conj_mul (k l x : Site N) :
    conj (character k x) * character l x = character (l-k) x := by
  simp only [character_apply, ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul,
    Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  congr 1
  abel

def normalization (N : ℕ) [NeZero N] : ℝ := (Real.sqrt (Fintype.card (Site N)))⁻¹

theorem normalization_squared :
    (normalization N : ℂ)^2 * (Fintype.card (Site N) : ℂ) = 1 := by
  have hc : 0 < (Fintype.card (Site N) : ℝ) := by exact_mod_cast Fintype.card_pos
  have hs : (Real.sqrt (Fintype.card (Site N)))^2 = (Fintype.card (Site N) : ℝ) :=
    Real.sq_sqrt hc.le
  have hn : Real.sqrt (Fintype.card (Site N)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hc)
  have h : (normalization N)^2 * (Fintype.card (Site N) : ℝ) = 1 := by
    rw [normalization, inv_pow, hs, inv_mul_cancel₀ hc.ne']
  exact_mod_cast h

def fourier (N : ℕ) [NeZero N] : Operator N :=
  fun x k => (normalization N : ℂ) * character k x

theorem fourier_star_mul : (fourier N)ᴴ * fourier N = 1 := by
  ext k l
  change (∑ x, conj ((normalization N : ℂ) * character k x) *
    ((normalization N : ℂ) * character l x)) = (1 : Operator N) k l
  simp only [map_mul, Complex.conj_ofReal]
  have ht (x : Site N) :
      (normalization N : ℂ) * conj (character k x) *
        ((normalization N : ℂ) * character l x) =
      (normalization N : ℂ)^2 * character (l-k) x := by
    rw [← character_conj_mul]
    ring
  simp_rw [ht]
  rw [← Finset.mul_sum, character_sum]
  by_cases h : k = l
  · subst l
    simp only [sub_self, if_true, Matrix.one_apply_eq]
    exact normalization_squared
  · have h' : l-k ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    simp [h', h]

theorem fourier_mul_star : fourier N * (fourier N)ᴴ = 1 :=
  Matrix.mul_eq_one_comm.mp fourier_star_mul

def fourierUnitary (N : ℕ) [NeZero N] : unitary (Operator N) :=
  ⟨fourier N, Unitary.mem_iff.mpr ⟨fourier_star_mul, fourier_mul_star⟩⟩

theorem site_coefficient (f : Site N → ℝ) (k l : Site N) :
    ((fourier N)ᴴ * Matrix.diagonal (fun x => (f x : ℂ)) * fourier N) k l =
      (normalization N : ℂ)^2 * ∑ x, (f x : ℂ) * character (l-k) x := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal]
  change (∑ x, conj ((normalization N : ℂ) * character k x) * (f x : ℂ) *
    ((normalization N : ℂ) * character l x)) = _
  simp only [map_mul, Complex.conj_ofReal, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [← character_conj_mul]
  ring

def shift (i : Fin 3) : Operator N :=
  fun x y => if y = x + Pi.single i 1 then 1 else 0

theorem shift_mul (i : Fin 3) (A : Operator N) (x k : Site N) :
    (shift (N := N) i * A) x k = A (x + Pi.single i 1) k := by
  simp [Matrix.mul_apply, shift]

theorem shift_fourier (i : Fin 3) :
    shift (N := N) i * fourier N =
      fourier N * Matrix.diagonal (fun k => ZMod.stdAddChar (k i)) := by
  ext x k
  rw [shift_mul, Matrix.mul_diagonal]
  change (normalization N : ℂ) * character k (x + Pi.single i 1) =
    (normalization N : ℂ) * character k x * ZMod.stdAddChar (k i)
  rw [AddChar.map_add_eq_mul, character_single]
  ring

theorem shift_diagonal (i : Fin 3) :
    (fourier N)ᴴ * shift i * fourier N =
      Matrix.diagonal (fun k => ZMod.stdAddChar (k i)) := by
  rw [Matrix.mul_assoc, shift_fourier, ← Matrix.mul_assoc, fourier_star_mul, one_mul]

def angle (k : Site N) (i : Fin 3) : ℝ := 2 * Real.pi * (k i).val / N

theorem phase_eq (k : Site N) (i : Fin 3) :
    ZMod.stdAddChar (k i) = Complex.exp (Complex.I * (angle k i : ℂ)) := by
  have h := ZMod.stdAddChar_coe (N := N) ((k i).val : ℤ)
  simp only [Int.cast_natCast, ZMod.natCast_zmod_val] at h
  rw [h]
  congr 1
  unfold angle
  push_cast
  ring

theorem shift_diagonal_phase (i : Fin 3) :
    (fourier N)ᴴ * shift i * fourier N =
      Matrix.diagonal (fun k => Complex.exp (Complex.I * (angle k i : ℂ))) := by
  rw [shift_diagonal]
  congr 1
  funext k
  exact phase_eq k i

end RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativeSpatialTorusFourier
