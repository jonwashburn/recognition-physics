import RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps.SeparableConvex
import RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps.DensityCompact
import RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps.DensityNormalization

noncomputable section
namespace RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
open Matrix
open scoped BigOperators ComplexOrder MatrixOrder Kronecker Matrix.Norms.Frobenius
variable {A B : Type*} [Fintype A] [Fintype B]

theorem pure_product_kronecker (u : A → ℂ) (v : B → ℂ) :
    pure (productVector u v) = pure u ⊗ₖ pure v := by
  ext p q
  simp only [pure, productVector, Matrix.vecMulVec_apply, Matrix.kroneckerMap_apply,
    Pi.star_apply, _root_.star_mul']
  ring

theorem separable_kronecker_of_positive [DecidableEq A] [DecidableEq B]
    {P : Operator A} {Q : Operator B} (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    Separable (P ⊗ₖ Q) := by
  obtain ⟨n,u,rfl⟩ := positive_sum_pure hP
  obtain ⟨m,v,rfl⟩ := positive_sum_pure hQ
  have he : (∑ i, pure (u i)) ⊗ₖ (∑ j, pure (v j)) =
      ∑ i, ∑ j, pure (productVector (u i) (v j)) := by
    ext p q
    simp only [pure_product_kronecker, Matrix.kroneckerMap_apply, Matrix.sum_apply,
      Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  rw [he]
  apply separable_finset_sum
  intro i _
  apply separable_finset_sum
  intro j _
  exact separable_pure_product (u i) (v j)

def ProductDensitySet : Set (Bipartite A B) :=
  {R | ∃ P : Operator A, ∃ Q : Operator B, Density P ∧ Density Q ∧ R = P ⊗ₖ Q}

theorem compact_productDensitySet : IsCompact (ProductDensitySet (A := A) (B := B)) := by
  classical
  let K := {P : Operator A | Density P} ×ˢ {Q : Operator B | Density Q}
  let f : Operator A × Operator B → Bipartite A B := fun z => z.1 ⊗ₖ z.2
  have hc : IsCompact K := compact_density.prod compact_density
  have hf : Continuous f := by
    refine continuous_matrix fun p q => ?_
    change Continuous (fun z : Operator A × Operator B =>
      z.1 p.1 q.1 * z.2 p.2 q.2)
    fun_prop
  have he : ProductDensitySet (A := A) (B := B) = f '' K := by
    ext R
    constructor
    · rintro ⟨P,Q,hP,hQ,rfl⟩
      exact ⟨(P,Q),⟨hP,hQ⟩,rfl⟩
    · rintro ⟨⟨P,Q⟩,⟨hP,hQ⟩,rfl⟩
      exact ⟨P,Q,hP,hQ,rfl⟩
  rw [he]
  exact hc.image hf

theorem productDensitySet_separable [DecidableEq A] [DecidableEq B]
    {R : Bipartite A B} (hR : R ∈ ProductDensitySet) : Separable R := by
  obtain ⟨P,Q,hP,hQ,rfl⟩ := hR
  exact separable_kronecker_of_positive hP.1 hQ.1

theorem productDensitySet_trace {R : Bipartite A B}
    (hR : R ∈ ProductDensitySet) : R.trace = 1 := by
  obtain ⟨P,Q,hP,hQ,rfl⟩ := hR
  rw [Matrix.trace_kronecker, hP.2, hQ.2, mul_one]

theorem pure_product_normalize (a₀ : A) (b₀ : B) (u : A → ℂ) (v : B → ℂ) :
    pure (productVector u v) =
      (((pure u).trace.re * (pure v).trace.re : ℝ) : ℂ) •
        (normalizeDensity a₀ (pure u) ⊗ₖ normalizeDensity b₀ (pure v)) := by
  calc
    _ = pure u ⊗ₖ pure v := pure_product_kronecker u v
    _ = (((pure u).trace.re : ℂ) • normalizeDensity a₀ (pure u)) ⊗ₖ
        (((pure v).trace.re : ℂ) • normalizeDensity b₀ (pure v)) := by
      rw [trace_smul_normalizeDensity a₀ (pure_positive u),
        trace_smul_normalizeDensity b₀ (pure_positive v)]
    _ = _ := by
      rw [Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul,
        ← Complex.ofReal_mul]

end RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
