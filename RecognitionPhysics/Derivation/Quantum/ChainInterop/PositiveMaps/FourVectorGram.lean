import RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps.RankOneMoments

noncomputable section
namespace RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
open Matrix
open scoped BigOperators ComplexOrder MatrixOrder

def fourColumns {B : Type*} (a b c d : B → ℂ) : Matrix B (Fin 4) ℂ :=
  fun i j => (![a, b, c, d] j) i

theorem paired_four_columns_gram {B : Type*} [Fintype B]
    (a b c d : B → ℂ)
    (hac : star a ⬝ᵥ a = star c ⬝ᵥ c)
    (hbd : star b ⬝ᵥ b = star d ⬝ᵥ d)
    (hab : star a ⬝ᵥ b = star d ⬝ᵥ c)
    (had : star a ⬝ᵥ d = star b ⬝ᵥ c) :
    (fourColumns c d a b)ᴴ * fourColumns c d a b =
      fun i j => star (((fourColumns a b c d)ᴴ * fourColumns a b c d) i j) := by
  ext i j
  fin_cases i <;> fin_cases j
  · change star c ⬝ᵥ c = star (star a ⬝ᵥ a)
    exact hac.symm.trans (Matrix.star_dotProduct a a)
  · change star c ⬝ᵥ d = star (star a ⬝ᵥ b)
    exact (Matrix.star_dotProduct c d).trans (congrArg star hab.symm)
  · change star c ⬝ᵥ a = star (star a ⬝ᵥ c)
    exact Matrix.star_dotProduct c a
  · change star c ⬝ᵥ b = star (star a ⬝ᵥ d)
    exact (Matrix.star_dotProduct c b).trans (congrArg star had.symm)
  · change star d ⬝ᵥ c = star (star b ⬝ᵥ a)
    exact hab.symm.trans (Matrix.star_dotProduct a b)
  · change star d ⬝ᵥ d = star (star b ⬝ᵥ b)
    exact hbd.symm.trans (Matrix.star_dotProduct b b)
  · change star d ⬝ᵥ a = star (star b ⬝ᵥ c)
    exact (Matrix.star_dotProduct d a).trans (congrArg star had)
  · change star d ⬝ᵥ b = star (star b ⬝ᵥ d)
    exact Matrix.star_dotProduct d b
  · change star a ⬝ᵥ c = star (star c ⬝ᵥ a)
    exact Matrix.star_dotProduct a c
  · change star a ⬝ᵥ d = star (star c ⬝ᵥ b)
    exact had.trans (Matrix.star_dotProduct b c)
  · change star a ⬝ᵥ a = star (star c ⬝ᵥ c)
    exact hac.trans (Matrix.star_dotProduct c c)
  · change star a ⬝ᵥ b = star (star c ⬝ᵥ d)
    exact hab.trans (Matrix.star_dotProduct d c)
  · change star b ⬝ᵥ c = star (star d ⬝ᵥ a)
    exact had.symm.trans (Matrix.star_dotProduct a d)
  · change star b ⬝ᵥ d = star (star d ⬝ᵥ b)
    exact Matrix.star_dotProduct b d
  · change star b ⬝ᵥ a = star (star d ⬝ᵥ c)
    exact (Matrix.star_dotProduct b a).trans (congrArg star hab)
  · change star b ⬝ᵥ b = star (star d ⬝ᵥ d)
    exact hbd.trans (Matrix.star_dotProduct d d)

theorem mulVec_adjoint_pairing {B I : Type*} [Fintype B] [Fintype I]
    (M : Matrix B I ℂ) (z : I → ℂ) (w : B → ℂ) :
    star (M *ᵥ z) ⬝ᵥ w = star z ⬝ᵥ (Mᴴ *ᵥ w) := by
  rw [Matrix.star_mulVec, dotProduct_mulVec]

theorem rank_one_four_columns_gram {B : Type*} [Fintype B]
    (M : Operator B) (x y : B → ℂ)
    (hc : Mᴴ * M - M * Mᴴ = pure y - pure x)
    (hn : star x ⬝ᵥ x = star y ⬝ᵥ y) :
    (fourColumns (M *ᵥ x) y (Mᴴ *ᵥ y) x)ᴴ *
      fourColumns (M *ᵥ x) y (Mᴴ *ᵥ y) x =
      fun i j => star (((fourColumns (Mᴴ *ᵥ y) x (M *ᵥ x) y)ᴴ *
        fourColumns (Mᴴ *ᵥ y) x (M *ᵥ x) y) i j) := by
  apply paired_four_columns_gram
  · exact rank_one_commutator_norm_balance M x y hc hn
  · exact hn
  · simpa only [Matrix.conjTranspose_conjTranspose] using
      mulVec_adjoint_pairing Mᴴ y x
  · have h := mulVec_adjoint_pairing Mᴴ y y
    simp only [Matrix.conjTranspose_conjTranspose] at h
    exact h.trans (rank_one_commutator_first_moment M x y hc)

theorem rank_one_four_columns_kernel {B : Type*} [Fintype B]
    (M : Operator B) (x y : B → ℂ)
    (hc : Mᴴ * M - M * Mᴴ = pure y - pure x)
    (hn : star x ⬝ᵥ x = star y ⬝ᵥ y)
    (a : Fin 4 → ℂ) (ha : fourColumns (Mᴴ *ᵥ y) x (M *ᵥ x) y *ᵥ a = 0) :
    fourColumns (M *ᵥ x) y (Mᴴ *ᵥ y) x *ᵥ star a = 0 := by
  exact conjugate_gram_kernel _ _ (rank_one_four_columns_gram M x y hc hn) a ha

end RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
