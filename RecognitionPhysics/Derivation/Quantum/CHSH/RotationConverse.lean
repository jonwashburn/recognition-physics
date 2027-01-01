import Mathlib
import RecognitionPhysics.Derivation.Quantum.CHSH.Rotation

namespace RecognitionPhysics.Derivation
namespace Quantum
namespace CHSH

open scoped BigOperators

theorem anticomm_of_symm_invol_rotate {m : ℕ} (M N : Fin m → Fin m → ℝ)
    (_hMsym : ∀ i j, M i j = M j i)
    (_hNsym : ∀ i j, N i j = N j i)
    (hMinv : ∀ i k, (∑ a : Fin m, M i a * M a k) = if i = k then (1:ℝ) else 0)
    (hNinv : ∀ i k, (∑ a : Fin m, N i a * N a k) = if i = k then (1:ℝ) else 0)
    (hrot : ∀ c s : ℝ, c ^ 2 + s ^ 2 = 1 → ∀ i k,
      (∑ a : Fin m, (c * M i a + s * N i a) * (c * M a k + s * N a k))
        = if i = k then (1:ℝ) else 0) :
    ∀ i k, (∑ a : Fin m, M i a * N a k) + (∑ a : Fin m, N i a * M a k) = 0 := by
  intro i k
  have hcs35 : (3/5 : ℝ) ^ 2 + (4/5 : ℝ) ^ 2 = 1 := by norm_num
  have h1 := hrot (3/5) (4/5) hcs35 i k
  have key : (∑ a : Fin m,
        ((3/5 : ℝ) * M i a + (4/5 : ℝ) * N i a) * ((3/5 : ℝ) * M a k + (4/5 : ℝ) * N a k))
      = (3/5 : ℝ) ^ 2 * (∑ a : Fin m, M i a * M a k)
        + (4/5 : ℝ) ^ 2 * (∑ a : Fin m, N i a * N a k)
        + (3/5 : ℝ) * (4/5 : ℝ)
          * ((∑ a : Fin m, M i a * N a k) + (∑ a : Fin m, N i a * M a k)) := by
    have h2 : ∀ a : Fin m,
        ((3/5 : ℝ) * M i a + (4/5 : ℝ) * N i a) * ((3/5 : ℝ) * M a k + (4/5 : ℝ) * N a k)
          = (3/5 : ℝ) ^ 2 * (M i a * M a k) + (4/5 : ℝ) ^ 2 * (N i a * N a k)
            + (3/5 : ℝ) * (4/5 : ℝ) * ((M i a * N a k) + (N i a * M a k)) := fun a => by ring
    rw [Finset.sum_congr rfl (fun a _ => h2 a)]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [key, hMinv i k, hNinv i k] at h1
  by_cases hik : i = k
  · rw [if_pos hik] at h1
    linarith
  · rw [if_neg hik] at h1
    linarith

theorem symm_invol_rotate_iff_anticomm {m : ℕ} (M N : Fin m → Fin m → ℝ)
    (hMsym : ∀ i j, M i j = M j i)
    (hNsym : ∀ i j, N i j = N j i)
    (hMinv : ∀ i k, (∑ a : Fin m, M i a * M a k) = if i = k then (1:ℝ) else 0)
    (hNinv : ∀ i k, (∑ a : Fin m, N i a * N a k) = if i = k then (1:ℝ) else 0) :
    (∀ c s : ℝ, c ^ 2 + s ^ 2 = 1 → ∀ i k,
        (∑ a : Fin m, (c * M i a + s * N i a) * (c * M a k + s * N a k))
          = if i = k then (1:ℝ) else 0)
      ↔ (∀ i k, (∑ a : Fin m, M i a * N a k) + (∑ a : Fin m, N i a * M a k) = 0) := by
  constructor
  · intro hrot
    exact anticomm_of_symm_invol_rotate M N hMsym hNsym hMinv hNinv hrot
  · intro hanti c s hcs
    exact (symm_invol_rotate M N hanti hNinv hMinv hNsym hMsym hcs).2

end CHSH
end Quantum
end RecognitionPhysics.Derivation
