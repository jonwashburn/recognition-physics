import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Topology.Category.TopCat.Sphere
import RecognitionPhysics.Forcing.ThreeDimensions.CircleHomology.Param
import RecognitionPhysics.Forcing.ThreeDimensions.CircleHomology.FundamentalSimplex
import RecognitionPhysics.Forcing.ThreeDimensions.CircleHomology.Target

/-!
# The singular chain complex of the circle and its fundamental 1-chain

The integral singular chain complex of `TopCat.sphere 1` and the singular
`1`-chain carried by the once-around simplex, with the proof that its boundary
is zero.
-/

namespace RecognitionPhysics
namespace Forcing
namespace ThreeDimensions
namespace CircleHomology
namespace CircleH1Computation

open CategoryTheory CategoryTheory.Limits ZeroObject Opposite

noncomputable section

abbrev sphereOneSingularIntChainComplex : ChainComplex (ModuleCat ℤ) ℕ :=
  ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat ℤ)).obj
    (ModuleCat.of ℤ ℤ)).obj (TopCat.sphere 1)

/-- The degree-`1` singular chain selecting the once-around fundamental
singular 1-simplex of `TopCat.sphere 1`.  It is the coproduct summand inclusion
corresponding to `fundamentalSphereOneSingularOneSimplex`. -/
noncomputable def fundamentalSphereOneSingularOneChain :
    ModuleCat.of ℤ ℤ ⟶ sphereOneSingularIntChainComplex.X 1 :=
  Sigma.ι
    (fun _ : (TopCat.toSSet.obj (TopCat.sphere 1)).obj (op (SimplexCategory.mk 1)) =>
      ModuleCat.of ℤ ℤ)
    CircleFundamentalSimplex.fundamentalSphereOneSingularOneSimplex

/-- The fundamental singular 1-chain has zero boundary.  This is the
chain-level form of the equal-faces theorem for the once-around singular
1-simplex. -/
theorem fundamentalSphereOneSingularOneChain_boundary_zero :
    fundamentalSphereOneSingularOneChain ≫ sphereOneSingularIntChainComplex.d 1 0 = 0 := by
  dsimp [fundamentalSphereOneSingularOneChain, sphereOneSingularIntChainComplex,
    AlgebraicTopology.singularChainComplexFunctor,
    AlgebraicTopology.SSet.singularChainComplexFunctor,
    AlgebraicTopology.alternatingFaceMapComplex,
    sigmaConst]
  rw [AlgebraicTopology.AlternatingFaceMapComplex.obj_d_eq]
  dsimp [AlgebraicTopology.AlternatingFaceMapComplex.objD]
  simp only [Fin.sum_univ_two, Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one,
    neg_zsmul, one_zsmul, Preadditive.comp_add, Preadditive.comp_neg]
  simp only [CategoryTheory.SimplicialObject.δ]
  dsimp [sigmaConst]
  simp only [Sigma.ι_comp_map', Category.id_comp]
  change Sigma.ι (fun x => ModuleCat.of ℤ ℤ)
        ((TopCat.toSSet.obj (TopCat.sphere 1)).δ (0 : Fin 2)
          CircleFundamentalSimplex.fundamentalSphereOneSingularOneSimplex) +
      -Sigma.ι (fun x => ModuleCat.of ℤ ℤ)
          ((TopCat.toSSet.obj (TopCat.sphere 1)).δ (1 : Fin 2)
            CircleFundamentalSimplex.fundamentalSphereOneSingularOneSimplex) =
    0
  rw [CircleFundamentalSimplex.fundamentalSphereOneSingularOneSimplex_faces_eq]
  simp

end

end CircleH1Computation
end CircleHomology
end ThreeDimensions
end Forcing
end RecognitionPhysics
