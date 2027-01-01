import Mathlib

/-!
# Rotating two symmetric involutions

For two anticommuting symmetric involutions M and N, every linear
combination cM + sN with c² + s² = 1 is another symmetric involution.
The two cross terms cancel.
-/

namespace RecognitionPhysics.Derivation
namespace Quantum
namespace CHSH

open scoped BigOperators

theorem symm_invol_rotate {m : ℕ} (M N : Fin m → Fin m → ℝ)
    (hanti : ∀ i k, (∑ a : Fin m, M i a * N a k) + (∑ a : Fin m, N i a * M a k) = 0)
    (hNinv : ∀ i k, (∑ a : Fin m, N i a * N a k) = if i = k then 1 else 0)
    (hMinv : ∀ i k, (∑ a : Fin m, M i a * M a k) = if i = k then 1 else 0)
    (hNsym : ∀ i j, N i j = N j i)
    (hMsym : ∀ i j, M i j = M j i)
    {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    (∀ i j, (c * M i j + s * N i j) = (c * M j i + s * N j i))
    ∧ (∀ i k, (∑ a : Fin m, (c * M i a + s * N i a) * (c * M a k + s * N a k))
        = if i = k then 1 else 0) := by
  refine ⟨fun i j => by rw [hMsym i j, hNsym i j], fun i k => ?_⟩
  have expand : ∀ a : Fin m,
      (c * M i a + s * N i a) * (c * M a k + s * N a k)
        = c ^ 2 * (M i a * M a k) + s ^ 2 * (N i a * N a k)
          + (c * s * (M i a * N a k) + c * s * (N i a * M a k)) := by
    intro a; ring
  calc (∑ a : Fin m, (c * M i a + s * N i a) * (c * M a k + s * N a k))
      = ∑ a : Fin m, (c ^ 2 * (M i a * M a k) + s ^ 2 * (N i a * N a k)
          + (c * s * (M i a * N a k) + c * s * (N i a * M a k))) :=
        Finset.sum_congr rfl (fun a _ => expand a)
    _ = c ^ 2 * (∑ a : Fin m, M i a * M a k) + s ^ 2 * (∑ a : Fin m, N i a * N a k)
          + c * s * ((∑ a : Fin m, M i a * N a k) + (∑ a : Fin m, N i a * M a k)) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        ring
    _ = if i = k then (1 : ℝ) else 0 := by
        rw [hMinv i k, hNinv i k, hanti i k, mul_zero, add_zero, ← add_mul, hcs, one_mul]

end CHSH
end Quantum
end RecognitionPhysics.Derivation
