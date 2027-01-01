import RecognitionPhysics.Derivation.Quantum.CubeExactControlChart
import Mathlib.Algebra.BigOperators.Fin

noncomputable section
namespace RecognitionPhysics.Derivation.Quantum.CubeFiniteControlProduct
open scoped BigOperators RightActions
variable {D E : Type*} [CStarAlgebra D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

def parameterProduct {m : ℕ} (g : Fin m → E → D) (x : E) : D :=
  (List.ofFn (fun i => g i x)).prod

theorem parameterProduct_zero {m : ℕ} (g : Fin m → E → D)
    (h0 : ∀ i, g i 0 = 1) : parameterProduct g 0 = 1 := by
  apply List.prod_eq_one
  intro x hx
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
  exact h0 i

theorem parameterProduct_mem {m : ℕ} (g : Fin m → E → D)
    (G : Submonoid D) (hG : ∀ i x, g i x ∈ G) (x : E) :
    parameterProduct g x ∈ G := by
  apply Submonoid.list_prod_mem
  intro y hy
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hy
  exact hG i x

theorem parameterProduct_strict {m : ℕ} (g : Fin m → E → D)
    (A : Fin m → E →L[ℝ] D) (h0 : ∀ i, g i 0 = 1)
    (hd : ∀ i, HasStrictFDerivAt (g i) (A i) 0) :
    HasStrictFDerivAt (parameterProduct g) (∑ i, A i) 0 := by
  have hp (l : List (Fin m)) : (l.map (fun i => g i 0)).prod = 1 := by
    apply List.prod_eq_one
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact h0 i
  have h := HasStrictFDerivAt.list_prod' (l := List.finRange m)
    (f := g) (f' := A) (fun i _ => hd i)
  simp only [hp, MulOpposite.op_one, one_smul] at h
  have hsum : (∑ i : Fin (List.finRange m).length,
      A (Fin.cast List.length_finRange i)) = ∑ i : Fin m, A i := by
    exact Fintype.sum_equiv (finCongr List.length_finRange) _ _ (fun _ => rfl)
  simp only [Fin.getElem_fin, List.getElem_finRange] at h
  rw [hsum] at h
  have heq : parameterProduct g =
      fun x : E => ((List.finRange m).map (fun i => g i x)).prod := by
    funext x
    exact congrArg List.prod List.ofFn_eq_map
  rw [heq]
  exact h

end RecognitionPhysics.Derivation.Quantum.CubeFiniteControlProduct
