import RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps.HorodeckiTwoFour
import RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps.Maps

noncomputable section
namespace RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
open Matrix
open scoped BigOperators ComplexOrder MatrixOrder

def localRestriction {A B C D : Type*} (f : C → A) (g : D → B)
    (X : Bipartite A B) : Bipartite C D :=
  X.submatrix (Prod.map f g) (Prod.map f g)

theorem localRestriction_separable {A B C D : Type*}
    (f : C → A) (g : D → B) {X : Bipartite A B}
    (h : Separable X) : Separable (localRestriction f g X) := by
  obtain ⟨n, v, w, rfl⟩ := h
  refine ⟨n, fun k => v k ∘ f, fun k => w k ∘ g, ?_⟩
  ext i j
  simp [localRestriction, pure, productVector, Matrix.submatrix,
    Matrix.vecMulVec_apply, Matrix.sum_apply]

theorem localRestriction_PPT {A B C D : Type*}
    (f : C → A) (g : D → B) {X : Bipartite A B}
    (h : PPT X) : PPT (localRestriction f g X) :=
  ⟨h.1.submatrix (Prod.map f g), h.2.submatrix (Prod.map f g)⟩

theorem localRestriction_retraction {A B C D : Type*}
    (f : A → C) (g : B → D) (r : C → A) (s : D → B)
    (hf : Function.LeftInverse r f) (hg : Function.LeftInverse s g)
    (X : Bipartite A B) :
    localRestriction f g (localRestriction r s X) = X := by
  ext i j
  simp [localRestriction, Matrix.submatrix, Prod.map,
    hf i.1, hf j.1, hg i.2, hg j.2]

theorem localRestriction_not_separable {A B C D : Type*}
    (f : A → C) (g : B → D) (r : C → A) (s : D → B)
    (hf : Function.LeftInverse r f) (hg : Function.LeftInverse s g)
    {X : Bipartite A B} (h : ¬Separable X) :
    ¬Separable (localRestriction r s X) := by
  intro hs
  have hp := localRestriction_separable f g hs
  rw [localRestriction_retraction f g r s hf hg] at hp
  exact h hp

def finRetraction {a d : ℕ} (ha : 0 < a) (i : Fin d) : Fin a :=
  if h : i.val < a then ⟨i.val, h⟩ else ⟨0, ha⟩

theorem finRetraction_leftInverse {a d : ℕ} (ha : 0 < a) (had : a ≤ d) :
    Function.LeftInverse (finRetraction ha) (Fin.castLE had) := by
  intro i
  apply Fin.ext
  simp [finRetraction, i.isLt]

theorem PPTComplete.mono {a b d e : ℕ} (ha : 0 < a) (hb : 0 < b)
    (had : a ≤ d) (hbe : b ≤ e) (h : PPTComplete d e) : PPTComplete a b := by
  intro X hX
  have hp := h (localRestriction (finRetraction ha) (finRetraction hb) X)
    (localRestriction_PPT _ _ hX)
  have hs := localRestriction_separable (Fin.castLE had) (Fin.castLE hbe) hp
  rw [localRestriction_retraction _ _ _ _
    (finRetraction_leftInverse ha had) (finRetraction_leftInverse hb hbe)] at hs
  exact hs

def swapFactors {A B : Type*} (X : Bipartite A B) : Bipartite B A :=
  X.submatrix Prod.swap Prod.swap

@[simp] theorem swapFactors_involutive {A B : Type*} (X : Bipartite A B) :
    swapFactors (swapFactors X) = X := rfl

theorem swapFactors_separable {A B : Type*} {X : Bipartite A B}
    (h : Separable X) : Separable (swapFactors X) := by
  obtain ⟨n, v, w, rfl⟩ := h
  refine ⟨n, w, v, ?_⟩
  ext i j
  simp [swapFactors, Matrix.submatrix, Matrix.sum_apply, pure, productVector,
    Matrix.vecMulVec_apply, Pi.star_apply, mul_comm]

theorem swapFactors_PPT {A B : Type*} [Fintype A] [Fintype B]
    {X : Bipartite A B} (h : PPT X) : PPT (swapFactors X) :=
  ⟨h.1.submatrix Prod.swap, h.left_positive.submatrix Prod.swap⟩

theorem PPTComplete.swap {d e : ℕ} (h : PPTComplete d e) : PPTComplete e d := by
  intro X hX
  have hs := swapFactors_separable (h _ (swapFactors_PPT hX))
  simpa using hs

theorem ppt_complete_product_le_six {d e : ℕ} (hd : 2 ≤ d) (he : 2 ≤ e)
    (h : PPTComplete d e) : d * e ≤ 6 := by
  by_cases hd3 : 3 ≤ d
  · by_cases he3 : 3 ≤ e
    · exact False.elim (ppt_incomplete_three_by_three
        (h.mono (by omega) (by omega) hd3 he3))
    · have he2 : e = 2 := by omega
      subst e
      by_cases hd4 : 4 ≤ d
      · exact False.elim (ppt_incomplete_two_by_four
          (h.swap.mono (by omega) (by omega) (by omega) hd4))
      · have hd' : d = 3 := by omega
        subst d
        norm_num
  · have hd2 : d = 2 := by omega
    subst d
    by_cases he4 : 4 ≤ e
    · exact False.elim (ppt_incomplete_two_by_four
        (h.mono (by omega) (by omega) (by omega) he4))
    · omega

end RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
