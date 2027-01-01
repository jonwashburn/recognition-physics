import Mathlib.LinearAlgebra.Basis.VectorSpace
import RecognitionPhysics.Derivation.Cost.CalibrationBoundary.LogEmbedding
import RecognitionPhysics.Derivation.Cost.CalibrationBoundary.RationalModuli
import RecognitionPhysics.Derivation.Cost.CalibrationBoundary.AdditiveRegularity

/-!
# Extending additive functions

The construction uses a basis over the rationals. It shows why dropping
a regularity condition matters when extending from a smaller domain.
-/

namespace RecognitionPhysics.Derivation
namespace Cost
namespace CalibrationBoundary

noncomputable section

open Set

namespace HamelExtension

abbrev RealPrimeWeights := PrimeExponents.RealPrimeWeights

def primeLogSet : Set ℝ :=
  Set.range fun p : Nat.Primes => Real.log (p : ℝ)

theorem linearIndepOn_primeLogSet : LinearIndepOn ℚ id primeLogSet := by
  exact linearIndependent_prime_logs.linearIndepOn_id

def primeLogHamelBasis :
    Module.Basis (linearIndepOn_primeLogSet.extend (Set.subset_univ primeLogSet)) ℚ ℝ :=
  Module.Basis.extend linearIndepOn_primeLogSet

private def hamelBasisValue (α : RealPrimeWeights)
    (i : linearIndepOn_primeLogSet.extend (Set.subset_univ primeLogSet)) : ℝ := by
  classical
  exact if h : (i : ℝ) ∈ primeLogSet then
    let h' : ∃ p : Nat.Primes, Real.log (p : ℝ) = (i : ℝ) := by
      simpa [primeLogSet] using h
    α ((Classical.choose h' : Nat.Primes) : ℕ)
  else 0

private theorem hamelBasisValue_prime (α : RealPrimeWeights) (p : Nat.Primes) :
    hamelBasisValue α
        ⟨Real.log (p : ℝ),
          linearIndepOn_primeLogSet.subset_extend (Set.subset_univ primeLogSet) ⟨p, rfl⟩⟩ =
      α p := by
  classical
  unfold hamelBasisValue
  rw [dif_pos]
  · dsimp
    congr
    apply linearIndependent_prime_logs.injective
    exact Classical.choose_spec
      (show ∃ p' : Nat.Primes, Real.log (p' : ℝ) = Real.log (p : ℝ) from ⟨p, rfl⟩)
  · exact ⟨p, rfl⟩

def hamelMap (α : RealPrimeWeights) : ℝ →ₗ[ℚ] ℝ :=
  primeLogHamelBasis.constr ℚ (hamelBasisValue α)

theorem hamelMap_apply_prime_log (α : RealPrimeWeights) (p : ℕ) (hp : Nat.Prime p) :
    hamelMap α (Real.log (p : ℝ)) = α p := by
  let pp : Nat.Primes := ⟨p, hp⟩
  rw [← show
      primeLogHamelBasis
          ⟨Real.log (pp : ℝ),
            linearIndepOn_primeLogSet.subset_extend (Set.subset_univ primeLogSet)
              ⟨pp, rfl⟩⟩ = Real.log (pp : ℝ) by
        simp [primeLogHamelBasis]]
  change (primeLogHamelBasis.constr ℚ (hamelBasisValue α))
      (primeLogHamelBasis
        ⟨Real.log (pp : ℝ),
          linearIndepOn_primeLogSet.subset_extend (Set.subset_univ primeLogSet)
            ⟨pp, rfl⟩⟩) = α p
  rw [Module.Basis.constr_basis]
  exact hamelBasisValue_prime α pp

theorem exists_hamelMap (α : RealPrimeWeights) :
    ∃ A : ℝ →ₗ[ℚ] ℝ, ∀ p : ℕ, Nat.Prime p → A (Real.log (p : ℝ)) = α p :=
  ⟨hamelMap α, hamelMap_apply_prime_log α⟩

theorem hamelMap_apply_log_toPositiveRational (α : RealPrimeWeights)
    (f : PrimeExponents) :
    hamelMap α (PositiveRationals.logEmbedding (PrimeExponents.toPositiveRational f)) =
      PrimeExponents.additiveOfWeights α f := by
  let b : PrimeExponents →+ ℝ :=
    { toFun := fun f =>
        hamelMap α (PositiveRationals.logEmbedding (PrimeExponents.toPositiveRational f))
      map_zero' := by simp
      map_add' := by
        intro f g
        rw [PrimeExponents.toPositiveRational_add,
          PositiveRationals.logEmbedding_mul]
        exact (hamelMap α).map_add _ _ }
  rcases PrimeExponents.additiveHom_eq_additiveOfWeights b with ⟨β, hβ, hb⟩
  calc
    hamelMap α (PositiveRationals.logEmbedding (PrimeExponents.toPositiveRational f)) =
        PrimeExponents.additiveOfWeights β f := hb f
    _ = PrimeExponents.additiveOfWeights α f := by
      unfold PrimeExponents.additiveOfWeights
      change ((f : ℕ →₀ ℤ).sum fun p n => (n : ℝ) * β p) =
        ((f : ℕ →₀ ℤ).sum fun p n => (n : ℝ) * α p)
      apply Finsupp.sum_congr
      intro p hp
      have hpprime : Nat.Prime p := f.2 p hp
      have hsingle :
          b (PrimeExponents.singlePrime p hpprime) = α p := by
        simpa [b, PositiveRationals.logEmbedding,
          PrimeExponents.toPositiveRational_singlePrime_coe p hpprime]
          using hamelMap_apply_prime_log α p hpprime
      rw [hβ p hpprime, hsingle]

theorem hamelMap_apply_log_rational (α : RealPrimeWeights) (q : PositiveRationals) :
    hamelMap α (PositiveRationals.logEmbedding q) =
      PrimeExponents.additiveOfWeights α q.primeExponents := by
  rw [← PositiveRationals.toPositiveRational_primeExponents q]
  simpa [PositiveRationals.primeExponents_toPositiveRational] using
    hamelMap_apply_log_toPositiveRational α q.primeExponents

def realAlgebraicExtensionCost (α : RealPrimeWeights) : ℝ → ℝ :=
  fun x => Real.cosh (hamelMap α (Real.log x)) - 1

theorem realAlgebraicExtensionCost_restricts_rational (α : RealPrimeWeights)
    (q : PositiveRationals) :
    realAlgebraicExtensionCost α ((q : ℚ) : ℝ) =
      PositiveRationals.rationalCost α q := by
  change Real.cosh (hamelMap α (PositiveRationals.logEmbedding q)) - 1 =
    Real.cosh (PrimeExponents.additiveOfWeights α q.primeExponents) - 1
  rw [hamelMap_apply_log_rational]

theorem realAlgebraicExtensionCost_nonnegative (α : RealPrimeWeights) (x : ℝ) :
    0 ≤ realAlgebraicExtensionCost α x := by
  dsimp [realAlgebraicExtensionCost]
  linarith [Real.one_le_cosh (hamelMap α (Real.log x))]

theorem realAlgebraicExtensionCost_rcl_on_pos (α : RealPrimeWeights)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    realAlgebraicExtensionCost α (x * y) + realAlgebraicExtensionCost α (x / y) =
      2 * realAlgebraicExtensionCost α x * realAlgebraicExtensionCost α y +
        2 * realAlgebraicExtensionCost α x + 2 * realAlgebraicExtensionCost α y := by
  let A := hamelMap α
  let u := A (Real.log x)
  let v := A (Real.log y)
  have hmul : A (Real.log (x * y)) = u + v := by
    rw [Real.log_mul hx.ne' hy.ne', LinearMap.map_add]
  have hdiv : A (Real.log (x / y)) = u - v := by
    rw [Real.log_div hx.ne' hy.ne']
    rw [map_sub]
  have hcosh := cosh_add_add_cosh_sub u v
  dsimp [realAlgebraicExtensionCost]
  rw [hmul, hdiv]
  nlinarith

def logLatticeAddHom (α : RealPrimeWeights) : PositiveRationals.logLattice →+ ℝ where
  toFun x := hamelMap α x
  map_zero' := by simp
  map_add' x y := by
    exact (hamelMap α).map_add x y

private def sharpWeights : RealPrimeWeights :=
  fun p => if p = 3 then 1 else 0

private theorem sharpWeights_two : sharpWeights 2 = 0 := by
  simp [sharpWeights]

private theorem sharpWeights_three : sharpWeights 3 = 1 := by
  simp [sharpWeights]

private theorem logLatticeAddHom_sharp_not_linear :
    ¬ PositiveRationals.IsLinearRestriction (logLatticeAddHom sharpWeights) := by
  rintro ⟨lam, hlam⟩
  let two : PositiveRationals.logLattice :=
    ⟨Real.log (2 : ℝ),
      ⟨⟨(2 : ℚ), by norm_num⟩, by norm_num [PositiveRationals.logEmbedding]⟩⟩
  let three : PositiveRationals.logLattice :=
    ⟨Real.log (3 : ℝ),
      ⟨⟨(3 : ℚ), by norm_num⟩, by norm_num [PositiveRationals.logEmbedding]⟩⟩
  have htwo : lam * Real.log (2 : ℝ) = 0 := by
    have hA2 : hamelMap sharpWeights (Real.log (2 : ℝ)) = 0 := by
      simpa [sharpWeights_two] using
        hamelMap_apply_prime_log sharpWeights 2 Nat.prime_two
    have hlin2 : hamelMap sharpWeights (Real.log (2 : ℝ)) =
        lam * Real.log (2 : ℝ) := by
      simpa [logLatticeAddHom, two] using hlam two
    rw [hA2] at hlin2
    exact hlin2.symm
  have hlog2 : Real.log (2 : ℝ) ≠ 0 :=
    (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  have hlam0 : lam = 0 := by
    exact (mul_eq_zero.mp htwo).resolve_right hlog2
  have hthree : lam * Real.log (3 : ℝ) = 1 := by
    have hA3 : hamelMap sharpWeights (Real.log (3 : ℝ)) = 1 := by
      simpa [sharpWeights_three] using
        hamelMap_apply_prime_log sharpWeights 3 Nat.prime_three
    have hlin3 : hamelMap sharpWeights (Real.log (3 : ℝ)) =
        lam * Real.log (3 : ℝ) := by
      simpa [logLatticeAddHom, three] using hlam three
    rw [hA3] at hlin3
    exact hlin3.symm
  simp [hlam0] at hthree

theorem exists_non_linear_discontinuous_additive_extension :
    ∃ α : RealPrimeWeights, ∃ A : ℝ →ₗ[ℚ] ℝ,
      (∀ p : ℕ, Nat.Prime p → A (Real.log (p : ℝ)) = α p) ∧
      ¬ (∃ lam : ℝ, ∀ x : ℝ, A x = lam * x) ∧
      ¬ Continuous (fun x : ℝ => A x) ∧
      ¬ ContinuousAt (logLatticeAddHom α) 0 := by
  refine ⟨sharpWeights, hamelMap sharpWeights, hamelMap_apply_prime_log sharpWeights, ?_, ?_, ?_⟩
  · rintro ⟨lam, hlam⟩
    exact logLatticeAddHom_sharp_not_linear ⟨lam, by
      intro x
      exact hlam x⟩
  · intro hcont
    exact logLatticeAddHom_sharp_not_linear
      ((PositiveRationals.continuousAt_zero_iff_isLinearRestriction
        (logLatticeAddHom sharpWeights)).mp
          ((hcont.comp continuous_subtype_val).continuousAt))
  · exact fun hcont0 =>
      logLatticeAddHom_sharp_not_linear
        ((PositiveRationals.continuousAt_zero_iff_isLinearRestriction
          (logLatticeAddHom sharpWeights)).mp hcont0)

end HamelExtension

end

end CalibrationBoundary
end Cost
end RecognitionPhysics.Derivation
