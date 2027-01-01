import RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps.ChoiPositive

noncomputable section
namespace RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
open Matrix
open scoped BigOperators ComplexOrder MatrixOrder

def DecomposableChoi {A B : Type*} [Fintype A] [Fintype B]
    (W : Bipartite A B) : Prop :=
  ∃ P Q : Bipartite A B, P.PosSemidef ∧ Q.PosSemidef ∧
    W = P + partialTransposeLeft Q

theorem mapFromChoi_partialTransposeLeft {A B : Type*}
    [Fintype A] [DecidableEq A] (W : Bipartite A B) :
    mapFromChoi (partialTransposeLeft W) =
      (mapFromChoi W).comp (transposeMap A) := by
  apply choiMatrix_injective
  rw [choiMatrix_mapFromChoi, choiMatrix_comp_transpose, choiMatrix_mapFromChoi]

theorem isDecomposable_iff_choi {A B : Type*}
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (Φ : OperatorMap A B) :
    IsDecomposable Φ ↔ DecomposableChoi (choiMatrix Φ) := by
  constructor
  · rintro ⟨P,Q,hP,hQ,rfl⟩
    exact ⟨choiMatrix P,choiMatrix Q,
      completelyPositive_positiveChoi hP, completelyPositive_positiveChoi hQ,
      by rw [choiMatrix_add,choiMatrix_comp_transpose]⟩
  · rintro ⟨P,Q,hP,hQ,hΦ⟩
    refine ⟨mapFromChoi P,mapFromChoi Q,
      positiveChoi_completelyPositive hP,positiveChoi_completelyPositive hQ,?_⟩
    apply choiMatrix_injective
    rw [choiMatrix_add,choiMatrix_comp_transpose,
      choiMatrix_mapFromChoi,choiMatrix_mapFromChoi]
    exact hΦ

end RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
