import Mathlib

/-!
# No signaling in the local response model

The marginal identities use the normalization of each local response
for each hidden value. The identities hold for the mixture specified
here without a positivity assumption on its weights.
-/

namespace RecognitionPhysics.Derivation
namespace Consciousness
namespace NoSignaling

open scoped BigOperators

abbrev Prob := ℝ

structure CondTableData (X Y A B : Type) [Fintype X] [Fintype Y] [Fintype A] [Fintype B] where
  table : X → Y → A → B → Prob

variable {X Y A B L : Type}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype L]

noncomputable def marginalA (P : CondTableData X Y A B) (x : X) (y : Y) (a : A) : Prob :=
  ∑ b : B, P.table x y a b

noncomputable def marginalB (P : CondTableData X Y A B) (x : X) (y : Y) (b : B) : Prob :=
  ∑ a : A, P.table x y a b

def NoSignalingA (P : CondTableData X Y A B) : Prop :=
  ∀ x : X, ∀ a : A, ∀ y1 y2 : Y, marginalA P x y1 a = marginalA P x y2 a

def NoSignalingB (P : CondTableData X Y A B) : Prop :=
  ∀ y : Y, ∀ b : B, ∀ x1 x2 : X, marginalB P x1 y b = marginalB P x2 y b

def NoSignalingProp (P : CondTableData X Y A B) : Prop :=
  NoSignalingA P ∧ NoSignalingB P

abbrev WeightFn (L : Type) := L → Prob

abbrev RespFnA (L X A : Type) := L → X → A → Prob

abbrev RespFnB (L Y B : Type) := L → Y → B → Prob

noncomputable def LHVP (w : WeightFn L) (PA : RespFnA L X A) (PB : RespFnB L Y B) :
    CondTableData X Y A B :=
  ⟨fun x y a b => ∑ l : L, w l * PA l x a * PB l y b⟩

def IsProbDist {α : Type} [Fintype α] (p : α → Prob) : Prop :=
  (∀ a, 0 ≤ p a) ∧ (∑ a, p a = 1)

lemma marginalA_LHVP_indep_y
    (w : WeightFn L) (PA : RespFnA L X A) (PB : RespFnB L Y B)
    (hPB : ∀ l : L, ∀ y : Y, ∑ b : B, PB l y b = 1)
    (x : X) (a : A) (y : Y) :
    marginalA (LHVP w PA PB) x y a = ∑ l : L, w l * PA l x a := by
  simp only [marginalA, LHVP]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hsumB : ∑ b : B, PB l y b = 1 := hPB l y
  have h1 : ∑ b : B, w l * PA l x a * PB l y b = w l * PA l x a * ∑ b : B, PB l y b := by
    rw [Finset.mul_sum]
  rw [h1, hsumB, mul_one]

lemma marginalB_LHVP_indep_x
    (w : WeightFn L) (PA : RespFnA L X A) (PB : RespFnB L Y B)
    (hPA : ∀ l : L, ∀ x : X, ∑ a : A, PA l x a = 1)
    (y : Y) (b : B) (x : X) :
    marginalB (LHVP w PA PB) x y b = ∑ l : L, w l * PB l y b := by
  simp only [marginalB, LHVP]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hsumA : ∑ a : A, PA l x a = 1 := hPA l x

  have h0 : ∑ a : A, w l * PA l x a * PB l y b = ∑ a : A, w l * PB l y b * PA l x a := by
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  rw [h0]
  have h1 : ∑ a : A, w l * PB l y b * PA l x a = w l * PB l y b * ∑ a : A, PA l x a := by
    rw [Finset.mul_sum]
  rw [h1, hsumA, mul_one]

theorem noSignaling_of_LHV
    (w : WeightFn L) (PA : RespFnA L X A) (PB : RespFnB L Y B)
    (hPA : ∀ l : L, ∀ x : X, ∑ a : A, PA l x a = 1)
    (hPB : ∀ l : L, ∀ y : Y, ∑ b : B, PB l y b = 1) :
    NoSignalingProp (LHVP w PA PB) := by
  constructor
  ·
    intro x a y1 y2
    rw [marginalA_LHVP_indep_y w PA PB hPB x a y1,
        marginalA_LHVP_indep_y w PA PB hPB x a y2]
  ·
    intro y b x1 x2
    rw [marginalB_LHVP_indep_x w PA PB hPA y b x1,
        marginalB_LHVP_indep_x w PA PB hPA y b x2]

end NoSignaling
end Consciousness
end RecognitionPhysics.Derivation
