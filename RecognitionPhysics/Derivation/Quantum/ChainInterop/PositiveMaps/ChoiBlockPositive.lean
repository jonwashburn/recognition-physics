import RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps.ChoiPositive
import Mathlib.Analysis.CStarAlgebra.PositiveLinearMap
import Mathlib.Analysis.CStarAlgebra.Matrix

noncomputable section
namespace RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
open Matrix
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator

theorem IsPositive.map_conjTranspose {A B : Type*}
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    {Φ : OperatorMap A B} (hΦ : IsPositive Φ) (X : Operator A) :
    Φ Xᴴ = (Φ X)ᴴ := by
  letI : CStarAlgebra (Operator A) := {}
  letI : CStarAlgebra (Operator B) := {}
  let f : Operator A →ₚ[ℂ] Operator B := PositiveLinearMap.mk₀ Φ
    (fun X hX => (hΦ X hX.posSemidef).nonneg)
  change f Xᴴ = (f X)ᴴ
  have h : f (star X) = star (f X) := map_star f X
  simpa only [Matrix.star_eq_conjTranspose] using h

theorem IsPositive.choi_isHermitian {A B : Type*}
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    {Φ : OperatorMap A B} (hΦ : IsPositive Φ) :
    (choiMatrix Φ).IsHermitian := by
  ext ⟨a,b⟩ ⟨c,d⟩
  have h := congrArg (fun Y => Y b d)
    (hΦ.map_conjTranspose (Matrix.single c a 1))
  simpa [choiMatrix, Matrix.conjTranspose_apply] using h.symm

def BlockPositive {A B : Type*} [Fintype A] [Fintype B]
    (W : Bipartite A B) : Prop :=
  W.IsHermitian ∧ ∀ u : A → ℂ, ∀ v : B → ℂ,
    0 ≤ star (productVector u v) ⬝ᵥ (W *ᵥ productVector u v)

theorem product_quadratic_mapFromChoi {A B : Type*}
    [Fintype A] [Fintype B] (W : Bipartite A B)
    (u : A → ℂ) (v : B → ℂ) :
    star (productVector u v) ⬝ᵥ (W *ᵥ productVector u v) =
      star v ⬝ᵥ (mapFromChoi W (pure (star u)) *ᵥ v) := by
  simp only [dotProduct, Matrix.mulVec, productVector, mapFromChoi, pure,
    Matrix.vecMulVec_apply, Pi.star_apply, _root_.star_mul', star_star,
    Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul]
  let f := fun a b c d => (star (u a) * star (v b)) *
    (W (a,b) (c,d) * (u c * v d))
  calc
    (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) =
        ∑ b, ∑ a, ∑ c, ∑ d, f a b c d := Finset.sum_comm
    _ = ∑ b, ∑ d, ∑ a, ∑ c, f a b c d := by
      apply Finset.sum_congr rfl
      intro b _
      calc
        (∑ a, ∑ c, ∑ d, f a b c d) =
            ∑ a, ∑ d, ∑ c, f a b c d := by
          apply Finset.sum_congr rfl
          intro a _
          exact Finset.sum_comm
        _ = _ := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro d _
      change (∑ a, ∑ c, f a b c d) = star (v b) *
        ((∑ a, ∑ c, W (a,b) (c,d) * (star (u a) * u c)) * v d)
      simp only [Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro c _
      dsimp [f]
      ring

theorem IsPositive.choi_blockPositive {A B : Type*}
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    {Φ : OperatorMap A B} (hΦ : IsPositive Φ) :
    BlockPositive (choiMatrix Φ) := by
  refine ⟨hΦ.choi_isHermitian, fun u v => ?_⟩
  rw [product_quadratic_mapFromChoi, mapFromChoi_choiMatrix]
  exact (hΦ _ (pure_positive _)).dotProduct_mulVec_nonneg v

theorem mapFromChoi_isHermitian {A B : Type*} [Fintype A]
    {W : Bipartite A B} (hW : W.IsHermitian)
    {X : Operator A} (hX : X.IsHermitian) :
    (mapFromChoi W X).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro b d
  change star (∑ a, ∑ c, W (a,d) (c,b) * X a c) =
    ∑ a, ∑ c, W (a,b) (c,d) * X a c
  simp only [star_sum, _root_.star_mul']
  simp_rw [hW.apply, hX.apply]
  exact Finset.sum_comm

theorem BlockPositive.mapFromChoi_positive {A B : Type*}
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    {W : Bipartite A B} (hW : BlockPositive W) :
    IsPositive (mapFromChoi W) := by
  have hp (u : A → ℂ) : (mapFromChoi W (pure u)).PosSemidef := by
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (mapFromChoi_isHermitian hW.1 (pure_positive u).isHermitian)
    intro v
    have h := hW.2 (star u) v
    rw [product_quadratic_mapFromChoi] at h
    simpa only [star_star] using h
  intro X hX
  obtain ⟨n,u,rfl⟩ := positive_sum_pure hX
  rw [map_sum]
  exact Matrix.posSemidef_sum _ (fun k _ => hp (u k))

theorem isPositive_iff_blockPositive {A B : Type*}
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (Φ : OperatorMap A B) :
    IsPositive Φ ↔ BlockPositive (choiMatrix Φ) := by
  refine ⟨IsPositive.choi_blockPositive, fun h => ?_⟩
  have hc := h.mapFromChoi_positive
  rwa [mapFromChoi_choiMatrix] at hc

end RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
