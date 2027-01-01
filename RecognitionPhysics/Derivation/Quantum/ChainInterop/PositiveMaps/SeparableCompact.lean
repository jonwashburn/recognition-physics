import RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps.SeparableProductDensity
import RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps.FiniteConvexHull

noncomputable section
namespace RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
open Matrix
open scoped BigOperators ComplexOrder MatrixOrder Kronecker Matrix.Norms.Frobenius
variable {A B : Type*} [Fintype A] [Fintype B]

def NormalizedSeparable (R : Bipartite A B) : Prop := Separable R ∧ R.trace = 1

theorem convex_normalizedSeparable :
    Convex ℝ {R : Bipartite A B | NormalizedSeparable R} := by
  rintro X hX Y hY a b ha hb hab
  refine ⟨(hX.1.smul a ha).add (hY.1.smul b hb),?_⟩
  rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hX.2, hY.2]
  change (a : ℂ) * 1 + (b : ℂ) * 1 = 1
  rw [mul_one, mul_one, ← Complex.ofReal_add, hab, Complex.ofReal_one]

theorem normalizedSeparable_eq_convexHull [DecidableEq A] [DecidableEq B]
    [Nonempty A] [Nonempty B] :
    {R : Bipartite A B | NormalizedSeparable R} =
      convexHull ℝ (ProductDensitySet (A := A) (B := B)) := by
  classical
  let a₀ : A := Classical.choice inferInstance
  let b₀ : B := Classical.choice inferInstance
  ext R
  constructor
  · rintro ⟨⟨n,u,v,hR⟩,hRT⟩
    let w : Fin n → ℝ := fun i => (pure (u i)).trace.re * (pure (v i)).trace.re
    let z : Fin n → Bipartite A B := fun i =>
      normalizeDensity a₀ (pure (u i)) ⊗ₖ normalizeDensity b₀ (pure (v i))
    have hz : ∀ i, z i ∈ ProductDensitySet := by
      intro i
      exact ⟨_,_,⟨normalizeDensity_positive a₀ (pure_positive _),
        normalizeDensity_trace a₀ (pure_positive _)⟩,
        ⟨normalizeDensity_positive b₀ (pure_positive _),
        normalizeDensity_trace b₀ (pure_positive _)⟩,rfl⟩
    have hw : ∀ i, 0 ≤ w i := by
      intro i
      exact mul_nonneg (Complex.nonneg_iff.mp (pure_positive (u i)).trace_nonneg).1
        (Complex.nonneg_iff.mp (pure_positive (v i)).trace_nonneg).1
    have hr : R = ∑ i, w i • z i := by
      rw [hR]
      apply Finset.sum_congr rfl
      intro i _
      exact pure_product_normalize a₀ b₀ (u i) (v i)
    have hs : ∑ i, w i = 1 := by
      have ht := congrArg (fun X : Bipartite A B => X.trace.re) hr
      simp only [Matrix.trace_sum, map_sum, Matrix.trace_smul,
        Complex.smul_re, smul_eq_mul, productDensitySet_trace (hz _),
        Complex.one_re, mul_one, hRT] at ht
      simpa using ht.symm
    have hm : (∑ i, w i • z i) ∈ convexHull ℝ ProductDensitySet := by
      simpa using (convex_convexHull ℝ (ProductDensitySet (A := A) (B := B))).sum_mem
        (t := Finset.univ) (w := w) (z := z) (fun i _ => hw i)
        (by simpa using hs) (fun i _ => subset_convexHull ℝ ProductDensitySet (hz i))
    rw [hr]
    exact hm
  · intro hR
    have hsub : ProductDensitySet (A := A) (B := B) ⊆
        {R : Bipartite A B | NormalizedSeparable R} :=
      fun _ h => ⟨productDensitySet_separable h,productDensitySet_trace h⟩
    exact (convexHull_min hsub convex_normalizedSeparable) hR

theorem compact_normalizedSeparable [DecidableEq A] [DecidableEq B]
    [Nonempty A] [Nonempty B] :
    IsCompact {R : Bipartite A B | NormalizedSeparable R} := by
  rw [normalizedSeparable_eq_convexHull]
  exact compact_convexHull compact_productDensitySet

end RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
