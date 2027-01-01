import RecognitionPhysics.Derivation.Foundation.NativePhotonUnboundedDirectSum

noncomputable section
namespace RecognitionPhysics.Derivation.Constants.AlphaGenesis.ChainPulseSignAlgebra

theorem partial_linear_sign {E : Type*} [AddCommGroup E] [Module ℂ E]
    (A : E →ₗ.[ℂ] E) (x y : A.domain) (p : Prop) [Decidable p]
    (hy : (y : E) = if p then -(x : E) else (x : E)) :
    A y = if p then -A x else A x := by
  by_cases hp : p
  · rw [if_pos hp] at hy ⊢
    have he : y = -x := Subtype.ext hy
    rw [he, LinearPMap.map_neg]
  · rw [if_neg hp] at hy ⊢
    have he : y = x := Subtype.ext hy
    rw [he]

theorem sign_add_cancel {E : Type*} [AddCommGroup E]
    (p : Prop) [Decidable p] (a b c : E) :
    (if p then -a else a) + c =
      (if p then -(a + b) else a + b) + (c - (if p then -b else b)) := by
  by_cases hp : p <;> simp only [hp, ite_true, ite_false] <;> abel

end RecognitionPhysics.Derivation.Constants.AlphaGenesis.ChainPulseSignAlgebra
