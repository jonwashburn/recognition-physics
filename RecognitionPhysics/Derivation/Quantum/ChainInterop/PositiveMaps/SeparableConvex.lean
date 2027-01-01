import RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps.FiniteSeparable
import Mathlib.Analysis.Convex.Basic

noncomputable section
namespace RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
open Matrix
open scoped BigOperators ComplexOrder MatrixOrder
variable {A B : Type*}

theorem Separable.add {X Y : Bipartite A B} (hX : Separable X) (hY : Separable Y) :
    Separable (X + Y) := by
  obtain ⟨n,u,v,hX⟩ := hX
  obtain ⟨m,a,b,hY⟩ := hY
  refine ⟨n+m,Fin.addCases u a,Fin.addCases v b,?_⟩
  rw [Fin.sum_univ_add]
  simp only [Fin.addCases_left, Fin.addCases_right]
  rw [← hX, ← hY]

theorem Separable.smul {X : Bipartite A B} (hX : Separable X)
    (t : ℝ) (ht : 0 ≤ t) : Separable (t • X) := by
  obtain ⟨n,u,v,hX⟩ := hX
  refine ⟨n,(fun i => (Real.sqrt t : ℂ) • u i),v,?_⟩
  rw [hX, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have he : productVector ((Real.sqrt t : ℂ) • u i) (v i) =
      (Real.sqrt t : ℂ) • productVector (u i) (v i) := by
    ext p
    simp only [productVector, Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [he, pure_smul, Complex.normSq_ofReal, Real.mul_self_sqrt ht]
  rfl

theorem convex_separable : Convex ℝ {X : Bipartite A B | Separable X} := by
  rintro X hX Y hY a b ha hb _
  exact (hX.smul a ha).add (hY.smul b hb)

theorem separable_pure_product (u : A → ℂ) (v : B → ℂ) :
    Separable (pure (productVector u v)) := by
  simpa using (separable_zero A B).prepend u v 1 (by norm_num)

theorem separable_finset_sum {I : Type*} (s : Finset I)
    (R : I → Bipartite A B) :
    (∀ i ∈ s, Separable (R i)) → Separable (∑ i ∈ s, R i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      intro _
      simpa using separable_zero A B
  | @insert i s hi ih =>
      intro h
      rw [Finset.sum_insert hi]
      exact (h i (Finset.mem_insert_self i s)).add
        (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

end RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
