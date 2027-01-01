import RecognitionPhysics.Derivation.Foundation.NativePhotonTensorInsertion
import RecognitionPhysics.Derivation.Foundation.NativePhotonOrthogonalSymmetrization
import RecognitionPhysics.Derivation.Foundation.NativePhotonAnnihilationPairing

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonInsertionPairing
open MeasureTheory
open NativePhotonDispersion NativePhotonMomentumMeasure NativePhotonFreeField
open NativePhotonTensorInsertion NativePhotonBosonicSector
open scoped BigOperators InnerProductSpace
noncomputable section

private theorem inner_map_of_norm_scale
    {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (T : E →L[ℂ] F) (c : ℝ)
    (hT : ∀ x, ‖T x‖ = c * ‖x‖) (x y : E) :
    inner ℂ (T x) (T y) = (c : ℂ) ^ 2 * inner ℂ x y := by
  have ha (u v : E) : T u + T v = T (u + v) := (map_add T u v).symm
  have hd (u v : E) : T u - T v = T (u - v) := (map_sub T u v).symm
  have hs (a : ℂ) (u : E) : a • T u = T (a • u) := (map_smul T a u).symm
  rw [inner_eq_sum_norm_sq_div_four (𝕜 := ℂ) (T x) (T y),
    inner_eq_sum_norm_sq_div_four (𝕜 := ℂ) x y]
  simp only [hs, ha, hd, hT, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_mul]
  ring

theorem insert_inner_same_left (n : ℕ) (g : RawSector 1) (f v : RawSector n) :
    inner ℂ (insert n g f) (insert n g v) = (‖g‖ : ℂ) ^ 2 * inner ℂ f v := by
  exact inner_map_of_norm_scale (insertCLM n g) ‖g‖ (insert_norm n g) f v

theorem insert_neg_left (n : ℕ) (g : RawSector 1) (f : RawSector n) :
    insert n (-g) f = -insert n g f := by
  simpa only [neg_one_smul] using insert_smul_left n (-1 : ℂ) g f

theorem insert_sub_left (n : ℕ) (g h : RawSector 1) (f : RawSector n) :
    insert n (g - h) f = insert n g f - insert n h f := by
  rw [sub_eq_add_neg, insert_add_left, insert_neg_left, sub_eq_add_neg]

theorem insert_inner (n : ℕ) (g h : RawSector 1) (f v : RawSector n) :
    inner ℂ (insert n g f) (insert n h v) = inner ℂ g h * inner ℂ f v := by
  have hp : inner ℂ (insert n g f) (insert n h v) =
        (inner ℂ (insert n (g + h) f) (insert n (g + h) v) -
          inner ℂ (insert n (g - h) f) (insert n (g - h) v) +
          (inner ℂ (insert n (g - Complex.I • h) f)
              (insert n (g - Complex.I • h) v) -
            inner ℂ (insert n (g + Complex.I • h) f)
              (insert n (g + Complex.I • h) v)) * Complex.I) / 4 := by
    simp only [insert_add_left, insert_sub_left, insert_smul_left,
      inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      inner_smul_left, inner_smul_right, Complex.conj_I]
    ring_nf <;> simp [Complex.I_sq] <;> ring
  rw [hp]
  simp only [insert_inner_same_left]
  rw [inner_eq_sum_norm_sq_div_four (𝕜 := ℂ) g h]
  have hI : (RCLike.I : ℂ) = Complex.I := rfl
  simp only [hI, RCLike.ofReal_eq_complex_ofReal]
  ring

theorem adjoint_insert (n : ℕ) (g h : RawSector 1) (f : RawSector n) :
    (insertCLM n g).adjoint (insert n h f) = inner ℂ g h • f := by
  apply ext_inner_left ℂ
  intro v
  rw [(insertCLM n g).adjoint_inner_right,
    insertCLM_apply, insert_inner, inner_smul_right]

end
end RecognitionPhysics.Derivation.Foundation.NativePhotonInsertionPairing
